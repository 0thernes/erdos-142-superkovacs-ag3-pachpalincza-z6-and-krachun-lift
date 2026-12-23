#!/usr/bin/env python3
"""
Opt-in Zenodo Draft Depositor for:
  erdos-142-superkovacs-ag3-pachpalincza-z6-and-krachun-lift

Reads `.zenodo.json` and uploads frozen release artifacts (`dist/*.pdf`, `dist/*.tar.gz`,
`CHECKSUMS.sha256`) to a NEW Zenodo DRAFT deposition (never auto-publishes; never fabricates
a DOI). Requires `ZENODO_TOKEN` in environment and explicit `--create-draft` flag.
"""

import json
import os
import pathlib
import sys
import urllib.request

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
API_BASE = os.environ.get("ZENODO_API_BASE", "https://zenodo.org/api")


def main() -> int:
    meta_path = REPO_ROOT / ".zenodo.json"
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    files = [
        REPO_ROOT / "dist" / "Donahue_2026_superkovacs_ag3_pachpalincza_z6_and_krachun_lift.pdf",
        REPO_ROOT / "dist" / "arxiv_submission.tar.gz",
        REPO_ROOT / "CHECKSUMS.sha256",
    ]
    missing = [str(p.relative_to(REPO_ROOT)) for p in files if not p.exists()]
    if "--dry-run" in sys.argv or "--create-draft" not in sys.argv:
        print("ZENODO_DEPOSIT_DRY_RUN:")
        print(f"  title: {meta['title']}")
        print(f"  creators: {meta['creators']}")
        print(f"  files: {[str(p.relative_to(REPO_ROOT)) for p in files]}")
        print(f"  missing: {missing}")
        print("  doi_status: null (not minted until author reviews & publishes draft on Zenodo)")
        return 0
    if missing:
        raise SystemExit(f"Missing release artifacts: {missing}")
    token = os.environ.get("ZENODO_TOKEN", "").strip()
    if not token:
        raise SystemExit("ZENODO_TOKEN not set; aborting without fabricating any DOI.")
    headers = {"Authorization": f"Bearer {token}", "Content-Type": "application/json"}
    req = urllib.request.Request(
        f"{API_BASE}/deposit/depositions",
        data=json.dumps({"metadata": meta}).encode("utf-8"),
        headers=headers,
        method="POST",
    )
    with urllib.request.urlopen(req) as resp:
        dep = json.loads(resp.read().decode("utf-8"))
    bucket_url = dep["links"]["bucket"]
    for p in files:
        put_req = urllib.request.Request(
            f"{bucket_url}/{p.name}",
            data=p.read_bytes(),
            headers={"Authorization": f"Bearer {token}"},
            method="PUT",
        )
        with urllib.request.urlopen(put_req) as r:
            r.read()
    print(f"DRAFT_CREATED: id={dep['id']} prereserve_doi={dep.get('metadata', {}).get('prereserve_doi', {}).get('doi')}")
    print("Review and publish manually in the Zenodo UI (this script never auto-publishes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
