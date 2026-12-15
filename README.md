![Verifereum](website/verifereum-logo-big.svg)

[![License: GPL v3](https://img.shields.io/badge/License-GPLv3-blue.svg)](https://www.gnu.org/licenses/gpl-3.0)
[![Website](https://img.shields.io/badge/website-verifereum.org-brightgreen)](https://verifereum.org)
[![Zulip](https://img.shields.io/badge/chat-Zulip-blue)](https://hol.zulipchat.com)

**A production-quality executable formal semantics of the Ethereum Virtual Machine in higher-order logic.**

Verifereum is an open-source project centred on a comprehensive formal semantics of the Ethereum Execution Layer's EVM, mechanised in the [HOL4 theorem prover](https://hol-theorem-prover.org). The semantics is executable by evaluation inside the logic and is designed as a foundation for smart contract verification, EVM program logics, and compiler verification targeting EVM bytecode.

## Why Verifereum?

- **Beyond Traditional Auditing**: While audits can find bugs, mathematical verification proves the *absence* of entire classes of vulnerabilities
- **High Stakes, Higher Standards**: With billions of dollars secured by smart contracts, formal verification offers the strongest security guarantees possible
- **Perfect Fit**: Ethereum's deterministic execution model, where code is expensive so applications are small, makes it an ideal candidate for formal verification

## Current Status

Verifereum contains a complete, production-quality formal semantics of the EVM Execution Layer in HOL4. It targets the live Ethereum network's current fork (Osaka); the Consensus Layer is not currently in scope.

The semantics is executable in the logic. This is not intended to be a fast EVM implementation, but it is how we run the conformance tests: Verifereum has approximately complete coverage of the [Ethereum Execution Spec Tests (EEST)](https://eest.ethereum.org/main/consuming_tests/blockchain_test/), with per-test results for the [checked runner](https://verifereum.org/table.html) (evaluation inside the logic) and the [unchecked runner](https://verifereum.org/table-unchecked.html) (native code, no proofs).

Beyond executable specification and test-suite validation, the repository contains machine-checked theorems about the semantics. The proof library includes frame-style theorems showing that EVM execution only mutates storage, transient storage, code, and nonce in the accounts and slots it is allowed to touch, plus gas monotonicity theorems showing that consumed gas in a frame only increases through execution, including across CALL/CREATE structure. These results support program verification and program-logic developments for EVM bytecode.

The [elliptic-curve proof guide](docs/crypto-proofs.md) indexes functional
correctness results for BN254, P-256, secp256k1 and BLS12-381, including
pairings, KZG and caller-visible precompile behavior. It records the
mathematical domains, theory layout, verification evidence and scope limits.

Block processing executes the deployed beacon-roots and block-history contracts
before transactions, then applies beacon-chain withdrawals and executes the
withdrawal-request and consolidation-request contracts. Each system call uses
the system address, 30 million execution gas, the block's base fee as gas price,
and fresh access and transient-storage sets (with any code-delegation target
initially warm). It charges no transaction fee and does not increment the
caller's nonce. Ordinary failures in the first two calls roll back their
account changes; empty code or failure in either
request contract invalidates the block. Request bytes come from the calls'
return data. The high-level ring-buffer and queue models remain available for
reasoning about canonical code.

The generic `run_system_transaction` dispatches direct precompile targets
natively, while checked calls still require nonempty stored target code.

The canonical-code correspondence statements in
`spec/prop/vfmSystemContractsScript.sml` compare both return bytes and the
entire resulting account state with these models. They require the target
account to contain the corresponding canonical runtime. The beacon-roots
statement bounds the timestamp below 2²⁵⁶; the history statement requires a
positive block number below 2²⁵⁶. Each request-queue statement requires the
head not to exceed the tail and the normalized excess plus the current
request count to be below 2²⁵⁶. Normalization maps the deployment inhibitor
(2²⁵⁶ − 1) to zero before adding the count. These bounds prevent EVM word
arithmetic from wrapping where the high-level models use natural numbers;
request storage keys may still wrap. The statements use collecting access
domains, so they do not require a precomputed access list.

Other active directions include:

- Program logic and proof infrastructure in `prog/`
- Support for compiler verification targeting the EVM
- The sister project [Vyper-HOL](https://github.com/verifereum/vyper-hol), developing Vyper semantics and compiler verification

## Project Structure

```
verifereum/
├── spec/           # Formal EVM specification
│   ├── vfmExecutionScript.sml    # EVM execution semantics
│   ├── vfmOperationScript.sml    # EVM operations
│   ├── vfmStateScript.sml        # EVM state model
│   └── prop/                     # Properties and proofs about EVM
├── prog/           # Program logic for verification
│   ├── vfmProgScript.sml         # Foundational separation logic and instruction rules
│   └── prop/                    # CALL clients and transaction/block frame proofs
├── util/           # Utilities (RLP, Merkle Patricia Trie, crypto primitives)
│   ├── recursiveLengthPrefixScript.sml
│   ├── merklePatriciaTrieScript.sml
│   ├── secp256k1Script.sml
│   ├── contractABIScript.sml
│   └── prop/                    # Crypto correctness proofs, grouped by dependency layer
│       ├── arithmetic/
│       ├── maps/
│       ├── pairing/
│       └── kzg/
├── tests/          # EVM test suite
├── website/        # Project website source
└── docs/           # Documentation
```

## Getting Started

Verifereum is developed in the [HOL4](https://hol-theorem-prover.org) theorem prover, which is written in Standard ML, and is built with [`holbuild`](https://github.com/HOL-Theorem-Prover/holbuild). The repository's `holproject.toml` is the source of truth for the project configuration and pinned HOL dependencies. The CI workflow (`.github/workflows/holbuild.yml`) is the recommended reference for the exact automated build.

For a local build, install `holbuild` v0.12.0 or later (`minimum_version` in `holproject.toml`) and run:

```bash
holbuild buildhol
holbuild -j"$(nproc)" build
```

`holbuild buildhol` builds and caches the HOL toolchain and dependencies specified by `holproject.toml`. A local build checks proof steps against holbuild's default 2.5 s tactic timeout; since holbuild 0.12.0 a step that times out fails the build even inside `TRY` or `ORELSE`. CI builds with `--skip-proof-steps`, so it does not check this.

Running the EEST conformance tests is described in [tests/README.md](tests/README.md).

Plain `Holmake` remains supported as a secondary check when a compatible HOL4 installation is already available, and is also checked in CI.

Release instructions, including the prebuilt holbuild archive artefact, are in [docs/release.md](docs/release.md).

## Contributing

We welcome contributors of all experience levels! See the [contributor guide](https://verifereum.org/contribute) for details on:

- Setting up your development environment
- Current project areas (EVM formalisation, verification experiments, performance improvements)
- Editor integration (Emacs, Vim, VSCode, Kakoune)

**Get involved:**
- Join us on [Zulip](https://hol.zulipchat.com) (Verifereum channel)
- Check [open issues](https://github.com/verifereum/verifereum/issues)
- Contact [Ramana (xrchz)](https://github.com/xrchz)

## Related Resources

- [HOL Theorem Prover](https://hol-theorem-prover.org)
- [Ethereum Execution Specs](https://github.com/ethereum/execution-specs) - Official Python EVM specification
- [evm.codes](https://evm.codes) - EVM opcode reference
- [Vyper-HOL](https://github.com/verifereum/vyper-hol) - Vyper semantics in HOL4

## License

Verifereum is free software, released under the [GNU General Public License v3](LICENSE).
