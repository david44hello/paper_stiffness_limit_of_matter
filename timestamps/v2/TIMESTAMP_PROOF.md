# Cryptographic Timestamp Proof — paper_stiffness_limit_of_matter (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_stiffness_limit_of_matter (v2)`
- **Proof Package Generated:** `2026-12-24 13:15:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `234d772237ded25f3ec9c2759abbd239daf5043ae8dc91e030b1cf83c6abb74c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 13:15:25 UTC** (signed by DigiCert, serial `0x3E776B629D8480293B0C67C5D43773D4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 13:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `stiffness_limit_of_matter_v2.pdf` | 557,002 | `69f483016ffbdcacb399efafa0f15a6d419205f06712cfc300d491ffaac449d4` |
| `stiffness_limit_of_matter_v2.tex` | 79,651 | `1ddfbfc875b3120fe7a5cb25b5adebb0032f73b843353ec973e656848cf9595f` |
| `stiffness_limit_of_matter_v2_source.zip` | 73,630 | `14af3b11ee765188714705b97a59c4b68de59bf3776786c69be8fdeeb791cf99` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `234d772237ded25f3ec9c2759abbd239daf5043ae8dc91e030b1cf83c6abb74c`) at **`2026-12-24 13:15:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `stiffness_limit_of_matter_v2.pdf.tsr` certifies `stiffness_limit_of_matter_v2.pdf` (SHA-256 `69f483016ffbdcacb399efafa0f15a6d419205f06712cfc300d491ffaac449d4`) at **`2026-12-24 13:15:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `234d772237ded25f3ec9c2759abbd239daf5043ae8dc91e030b1cf83c6abb74c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 13:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `stiffness_limit_of_matter_v2.pdf.ots` certifies `stiffness_limit_of_matter_v2.pdf` (SHA-256 `69f483016ffbdcacb399efafa0f15a6d419205f06712cfc300d491ffaac449d4`) — **Pending Bitcoin confirmation — submitted 2026-12-24 13:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25601211
- **GitHub:** https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25601211`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_stiffness_limit_of_matter`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `stiffness_limit_of_matter_v2.pdf` and `stiffness_limit_of_matter_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
