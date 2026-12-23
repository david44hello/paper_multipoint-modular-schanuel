# Cryptographic Timestamp Proof — paper_multipoint-modular-schanuel (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_multipoint-modular-schanuel (v3)`
- **Proof Package Generated:** `2026-12-23 09:56:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1bdee182190d922d115b39ca9f1387d46e30e24e7c9e2535dd01f16f62e66cf0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:56:38 UTC** (signed by DigiCert, serial `0x811E8FBF497E2FD6F7352DF7B6F557DE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:56 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `multipoint_modular_schanuel_v3_frozen.pdf` | 948,079 | `65ca44081b3cf33761c66d66b789118147e8c5a1616d8ed4197138199c587461` |
| `multipoint_modular_schanuel_v3.tex` | 207,267 | `7b75e7ced8e91037b27608eaac582eaeb9ba478543144349fe2546c6870c2228` |
| `multipoint_modular_schanuel_v3_source.zip` | 65,843 | `33c9c630b8398eb338656fed885ffaa87b59a957c50fa748d92f05a308daa68a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1bdee182190d922d115b39ca9f1387d46e30e24e7c9e2535dd01f16f62e66cf0`) at **`2026-12-23 09:56:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `multipoint_modular_schanuel_v3_frozen.pdf.tsr` certifies `multipoint_modular_schanuel_v3_frozen.pdf` (SHA-256 `65ca44081b3cf33761c66d66b789118147e8c5a1616d8ed4197138199c587461`) at **`2026-12-23 09:56:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1bdee182190d922d115b39ca9f1387d46e30e24e7c9e2535dd01f16f62e66cf0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `multipoint_modular_schanuel_v3_frozen.pdf.ots` certifies `multipoint_modular_schanuel_v3_frozen.pdf` (SHA-256 `65ca44081b3cf33761c66d66b789118147e8c5a1616d8ed4197138199c587461`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560388
- **GitHub:** https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560388`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_multipoint-modular-schanuel`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_multipoint-modular-schanuel (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `multipoint_modular_schanuel_v3_frozen.pdf` and `multipoint_modular_schanuel_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
