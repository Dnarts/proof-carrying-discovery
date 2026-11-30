#!/usr/bin/env python3
"""Reconstruct the exact Recursive Switching v6.1 release from Git-tracked segments."""
import argparse
import hashlib
import io
from pathlib import Path
import urllib.request
import zipfile

BASE_URL = "https://raw.githubusercontent.com/Dnarts/proof-carrying-discovery/main/papers/recursive-switching-np-up/"
ZIP_SHA256 = "e29e252b50f0cf626c1a6bb7b721137a43d85ad534cb373c3e07501a86e1d8f7"
G9C_SHA256 = "c1f8fe480017a9cd6c3ebd235490f4fe2c4b9868dbaeaa03bba4fe4dfdca04c4"
PARTS = [('verification/bundle_parts/rs_bundle.zip.part-00', 540672, '35e475e77b04f4edc75fb41469327e82d6f670b92b1f677076fe3dcfd3697728'), ('verification/bundle_parts/rs_bundle.zip.part-01', 540672, '1def9a306e00b677f5174cfd109feae4cc0aa1febe3103a243d029768b1d2338'), ('verification/bundle_parts/rs_bundle.zip.part-02', 540672, 'c52bab053924c780c2cb1407f3b394b389b43876994cbbfab14f1ab8c4b1c804'), ('verification/bundle_parts/rs_bundle.zip.part-03', 540672, '239587d69e4b1287bf8c17de15f8cbc0ba1586e042c3669c331a21585ab5870c'), ('verification/bundle_parts/rs_bundle.zip.part-04', 540672, '720f2b8ed1736420edb5826898bae730adddd649be697cc99621d1ce0643325a'), ('verification/bundle_parts/rs_bundle.zip.part-05', 540672, 'cb89afcaf7ba6dc9ae1c455116218aaadd3b1502d80d3ec323d17d374284769b'), ('verification/bundle_parts/rs_bundle.zip.part-06', 540672, '639f60482b78a72386e38f20b2c92267ca4956de8b74e38aa4abf3ce35881f2b'), ('verification/bundle_parts/rs_bundle.zip.part-07', 540672, '73bbaac9d406d536a50ec98282b4e73a6e2c55363c0130d63711ccc0ab948d3a'), ('verification/bundle_parts/rs_bundle.zip.part-08', 540672, '39c944c55d4bed0f512aebb729a6eae595c194a231e287ffbcae6b085fe2ccae'), ('verification/bundle_parts/rs_bundle.zip.part-09', 540672, '4a71ee4d4ec3e8fde5f64bb2c722f585d9c2a493997144133438f5c8156753f4'), ('verification/bundle_parts/rs_bundle.zip.part-10', 540672, 'ddd1efe1238fc87491d49c64b2507d6f4c9bb933127f35bc7b893dd6dc1ceaea'), ('verification/bundle_parts/rs_bundle.zip.part-11', 540672, '2fb2a163ee82b74e79d4814b10e4d8bebb915a3c47494a70898629cc065d1ef9'), ('verification/bundle_parts/rs_bundle.zip.part-12', 540672, 'ee68e0376f5b4e2fd14e2c9d3b220c20fe092c70a658f248a53d3616908d631d'), ('verification/bundle_parts/rs_bundle.zip.part-13', 447979, 'ed0e2a244e5f14511c40b50eaa231ae2c8b68d5ac158873828fe00d389729774')]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def verify_archive(data):
    if digest(data) != ZIP_SHA256:
        raise ValueError("Complete archive SHA-256 mismatch")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        if z.testzip() is not None:
            raise ValueError("Archive CRC check failed")
        for line in z.read("SHA256SUMS.txt").decode().splitlines():
            expected, name = line.split(maxsplit=1)
            if digest(z.read(name.strip())) != expected:
                raise ValueError(f"Internal manifest mismatch: {name}")
        g9c = z.read("verification/RS_Parallel_Cycle_18_G9c_LINUX_VERIFIED.zip")
        if digest(g9c) != G9C_SHA256:
            raise ValueError("Frozen G9c archive SHA-256 mismatch")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="Download missing segments from the public repository")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    target = root / "rs_bundle.zip"
    if target.exists():
        verify_archive(target.read_bytes())
        print(f"Already verified: {target}")
        return
    chunks = []
    for name, size, expected in PARTS:
        source = root / name
        if source.is_file():
            data = source.read_bytes()
        elif args.download:
            with urllib.request.urlopen(BASE_URL + name, timeout=60) as response:
                data = response.read(size + 1)
        else:
            raise FileNotFoundError(f"{source}; run with --download or use a full checkout")
        if len(data) != size or digest(data) != expected:
            raise ValueError(f"Segment check failed: {name}")
        chunks.append(data)
    data = b"".join(chunks)
    verify_archive(data)
    with target.open("xb") as f:
        f.write(data)
    print(f"Verified exact release: {target} ({len(data)} bytes)")

if __name__ == "__main__":
    main()
