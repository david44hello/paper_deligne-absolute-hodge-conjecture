# Cryptographic Timestamp Proof — paper_deligne-absolute-hodge-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_deligne-absolute-hodge-conjecture (v3)`
- **Proof Package Generated:** `2026-12-23 16:39:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4e056b81a041c343a5f3452a9f9c57e12050ac5d770bcda56ddd1961998f6ba6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:39:25 UTC** (signed by DigiCert, serial `0xD6B717059668939A2221064689EB58DE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `deligne_absolute_hodge_v3.pdf` | 872,747 | `a76acb4abca580256d359eb6600abc7de6c252833284511e5b1946e9739a64ec` |
| `deligne_absolute_hodge_v3.tex` | 155,320 | `839a46240885037e15caa6bc18a6468ada4cec260b9013bc9550314f0db7fa20` |
| `deligne_absolute_hodge_v3_source.zip` | 47,758 | `6768273e54373b09caeca6a4d32abeac504076c12c0ff9993f9260f8e319d66a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4e056b81a041c343a5f3452a9f9c57e12050ac5d770bcda56ddd1961998f6ba6`) at **`2026-12-23 16:39:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `deligne_absolute_hodge_v3.pdf.tsr` certifies `deligne_absolute_hodge_v3.pdf` (SHA-256 `a76acb4abca580256d359eb6600abc7de6c252833284511e5b1946e9739a64ec`) at **`2026-12-23 16:39:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4e056b81a041c343a5f3452a9f9c57e12050ac5d770bcda56ddd1961998f6ba6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `deligne_absolute_hodge_v3.pdf.ots` certifies `deligne_absolute_hodge_v3.pdf` (SHA-256 `a76acb4abca580256d359eb6600abc7de6c252833284511e5b1946e9739a64ec`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25574650
- **GitHub:** https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25574650`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_deligne-absolute-hodge-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `deligne_absolute_hodge_v3.pdf` and `deligne_absolute_hodge_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
