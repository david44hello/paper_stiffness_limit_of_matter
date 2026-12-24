# Cryptographic Timestamp Proof — paper_stiffness_limit_of_matter (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_stiffness_limit_of_matter (v1)`
- **Proof Package Generated:** `2026-12-24 08:31:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `aca9cfae9390c766bddda5393ab8db9ad807055148168ed957de7f0be75d7738`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 08:31:32 UTC** (signed by DigiCert, serial `0xD059A465573D72E32995F66015D7391F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 08:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `stiffness_limit_of_matter_v1.pdf` | 534,502 | `1a395045241694f005a8de431393cd12044bbf9c298960a6857208f36a126e5b` |
| `stiffness_limit_of_matter_v1.tex` | 79,299 | `f93d49d0532a48e9ce4b0f0516c2fd2450abef3861f72d6dc12a684c782c7638` |
| `stiffness_limit_of_matter_v1_source.zip` | 73,544 | `95bc8cd04e6455404e6adc909aa0d778752086f27d3bc45aa5bd22d69e10c17c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `aca9cfae9390c766bddda5393ab8db9ad807055148168ed957de7f0be75d7738`) at **`2026-12-24 08:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `stiffness_limit_of_matter_v1.pdf.tsr` certifies `stiffness_limit_of_matter_v1.pdf` (SHA-256 `1a395045241694f005a8de431393cd12044bbf9c298960a6857208f36a126e5b`) at **`2026-12-24 08:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `aca9cfae9390c766bddda5393ab8db9ad807055148168ed957de7f0be75d7738`) — **Pending Bitcoin confirmation — submitted 2026-12-24 08:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `stiffness_limit_of_matter_v1.pdf.ots` certifies `stiffness_limit_of_matter_v1.pdf` (SHA-256 `1a395045241694f005a8de431393cd12044bbf9c298960a6857208f36a126e5b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 08:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25592989
- **GitHub:** https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25592989`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_stiffness_limit_of_matter`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_stiffness_limit_of_matter (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `stiffness_limit_of_matter_v1.pdf` and `stiffness_limit_of_matter_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
