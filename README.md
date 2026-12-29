FrodoKEM: Learning with Errors Key Encapsulation
================================================

This research fork contains the C and Python implementations of FrodoKEM, a key encapsulation mechanism based on Learning with Errors (LWE) [1,3], and Lean formalizations of selected algorithms and security reductions.

**[What the proofs cover and how to check them](Lean/VERIFICATION.md)** · [Build instructions](Lean/BUILD.md) · [Multi-target paper](Lean/MultiTarget/FrodoKEM-CCA-CPA-theorems.pdf)

The [multi-target reductions](Lean/MultiTarget/README.md) bound chosen-ciphertext advantage for **standard salted FrodoKEM** in ideal oracle models. A complete bound needs a chosen-plaintext advantage for the specific FrodoPKE test at its simulation cost. The tables report the additive loss. At the paper's budget of $2^{64}$ attempted decapsulations both quantum bounds for FrodoKEM-640 are vacuous.

The [byte-level proofs](Lean/FactoredFrodo/README.md) concern callers extracted from a [patched scalar snapshot](Lean/FactoredFrodo/CRef_to_Lean/SOURCE.md). The C sources in this checkout differ from that snapshot. The proofs give no guarantee about timing, side channels or compiled binaries.

## Variants

Standard FrodoKEM uses a longer sampling seed and a public salt to support many ciphertexts per key. The ephemeral variant, eFrodoKEM, is intended for limited key reuse [3]. Both have AES128 and SHAKE128 variants for generating the public matrix. The AES comparisons below are design targets.

| Dimension | Parameter sets | Security target |
| --- | --- | --- |
| 640 | FrodoKEM-640 and eFrodoKEM-640 | AES-128 |
| 976 | FrodoKEM-976 and eFrodoKEM-976 | AES-192 |
| 1344 | FrodoKEM-1344 and eFrodoKEM-1344 | AES-256 |

The library was developed by the [FrodoKEM team](https://frodokem.org/#team) and [Microsoft Research](http://research.microsoft.com/) for experimentation purposes.

## Contents

* [`common` folder](common/): random functions, implementations of AES and SHA-3.
* [`eFrodoKEM` folder](eFrodoKEM/): C and Python3 implementations of eFrodoKEM.
* [`estimates` folder](estimates/): cryptanalysis estimates of FrodoKEM reported in [3].
* [`FrodoKEM` folder](FrodoKEM/): C and Python3 implementations of standard FrodoKEM.
* [Multi-target security of FrodoKEM](Lean/MultiTarget/FrodoKEM-CCA-CPA-theorems.pdf) with [Lean proofs and concrete bounds](Lean/MultiTarget/README.md).
* [Lean security proofs](Lean/FrodoSecurity/SECURITY-CLAIMS.md) and [GHS25 printed and verified bounds](Lean/GHS25/README.md), with [build instructions](Lean/BUILD.md).
* [`LICENSE`](LICENSE): MIT license file.
* [`README.md`](README.md): this readme file.

## Supported Platforms

The FrodoKEM library is supported on a wide range of platforms including x64, x86, ARM, PowerPC and s390x processors running Windows, Linux or macOS,
and supports both little-endian and big-endian formats. 
We have tested the library with Microsoft Visual Studio, GNU GCC, and clang.

## License

This software is licensed under the MIT License; see the LICENSE file for details.
The Python3 implementation is licensed under the Creative Commons Zero v1.0 Universal license.
It includes some third party modules that are licensed differently. In particular:

- `common/aes/aes_c.c`: public domain
- `common/aes/aes_ni.c`: public domain
- `common/sha3/fips202.c`: public domain
- `common/sha3/fips202x4.c`: public domain
- `common/sha3/keccak4x`: all files in this folder are public domain ([CC0](http://creativecommons.org/publicdomain/zero/1.0/)), excepting
- `common/sha3/keccak4x/brg_endian.h` which is copyrighted by Brian Gladman and comes with a BSD 3-clause license.
- `<FrodoKEM_variant>/tests/ds_benchmark.h`: public domain
- `<FrodoKEM_variant>/tests/PQCtestKAT_kem<#>.c`: copyrighted by Lawrence E. Bassham 
- `<FrodoKEM_variant>/tests/PQCtestKAT_kem<#>_shake.c`: copyrighted by Lawrence E. Bassham
- `<FrodoKEM_variant>/tests/rng.c`: copyrighted by Lawrence E. Bassham 

# References

[1]  Erdem Alkim, Joppe W. Bos, Léo Ducas, Karen Easterbrook, Brian LaMacchia, Patrick Longa, Ilya Mironov, Michael Naehrig, Valeria Nikolaenko, Chris Peikert, Ananth Raghunathan, and Douglas Stebila, 
"FrodoKEM: Learning With Errors Key Encapsulation". Submission to the NIST Post-Quantum Standardization project, 2021-2023. The round 3 specification of FrodoKEM is available [`here`](https://frodokem.org/files/FrodoKEM-specification-20210604.pdf). 

[2]  Joppe W. Bos, Craig Costello, Léo Ducas, Ilya Mironov, Michael Naehrig, Valeria Nikolaenko, Ananth Raghunathan, and Douglas Stebila, 
"Frodo: Take off the ring! Practical, quantum-secure key exchange from LWE". 
ACM CCS 2016, 2016. The preprint version is available [`here`](http://eprint.iacr.org/2016/659).

[3] Lewis Glabush, Patrick Longa, Michael Naehrig, Chris Peikert, Douglas Stebila, and Fernando Virdia,
"FrodoKEM: A CCA-Secure Learning With Errors Key Encapsulation Mechanism". IACR Communications in Cryptology (to appear), 2025.

# Contributing

This project has adopted the [Microsoft Open Source Code of Conduct](https://opensource.microsoft.com/codeofconduct/). For more information see the [Code of Conduct FAQ](https://opensource.microsoft.com/codeofconduct/faq/) or contact [opencode@microsoft.com](mailto:opencode@microsoft.com) with any additional questions or comments.
