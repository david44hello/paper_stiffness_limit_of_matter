# Cryptographic Timestamp Proof — paper_stiffness_limit_of_matter (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_stiffness_limit_of_matter (v3)`
- **Proof Package Generated:** `2026-12-29 00:58:57 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d6f0dcd3eda1982f30e2dfa42ebe03da861b0617db3a79941b5120e819cdcc6a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 00:58:51 UTC** (signed by DigiCert, serial `0xA9E2EC6BE7867A6E5C353EE9AF8F2C51`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 00:58 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `stiffness_limit_of_matter_v3.pdf` | 648,189 | `a48e0b4d47bb863aa1e2cd280d9696c083b269edffb40f740f084763ca495a47` |
| `stiffness_limit_of_matter_v3.tex` | 96,215 | `6d641ab74b80b71d1738d0a21aab6ca40e58436869d23f2bccea8118fca6c3a1` |
| `stiffness_limit_of_matter_v3_source.zip` | 175,716 | `4c4f07b0dc06851a18cfe9bf7319b8f02b80e059ebcb30c67abbd9f9950dc3bf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d6f0dcd3eda1982f30e2dfa42ebe03da861b0617db3a79941b5120e819cdcc6a`) at **`2026-12-29 00:58:51 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `stiffness_limit_of_matter_v3.pdf.tsr` certifies `stiffness_limit_of_matter_v3.pdf` (SHA-256 `a48e0b4d47bb863aa1e2cd280d9696c083b269edffb40f740f084763ca495a47`) at **`2026-12-29 00:58:51 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d6f0dcd3eda1982f30e2dfa42ebe03da861b0617db3a79941b5120e819cdcc6a`) — **Pending Bitcoin confirmation — submitted 2026-12-29 00:58 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `stiffness_limit_of_matter_v3.pdf.ots` certifies `stiffness_limit_of_matter_v3.pdf` (SHA-256 `a48e0b4d47bb863aa1e2cd280d9696c083b269edffb40f740f084763ca495a47`) — **Pending Bitcoin confirmation — submitted 2026-12-29 00:58 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25734223
- **GitHub:** https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25734223`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_stiffness_limit_of_matter`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_stiffness_limit_of_matter (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `stiffness_limit_of_matter_v3.pdf` and `stiffness_limit_of_matter_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
