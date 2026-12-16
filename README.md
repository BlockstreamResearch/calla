<p align="center">
  <img src="assets/calla-logo.svg" width="130" alt="CALLA logo: a calla lily">
</p>

<h1 align="center">CALLA</h1>

<p align="center">
  <b>Post-Quantum Confidential Assets</b>
</p>

<p align="center">
  <a href="calla.pdf">Paper (PDF)</a> ·
  <a href="https://eprint.iacr.org/2026/3211">ePrint</a> ·
  <a href="formal-verification">Lean 4 formalization</a>
</p>

---

CALLA hides the **amounts** and the **asset types** of every transaction, while anyone can still check that no value was created out of thin air.
Unlike the confidential transactions deployed today in Liquid, Monero or Mimblewimble, which rest on discrete logarithms, CALLA is designed to stay secure against quantum computers.

CALLA is planned to be a family of constructions. The first one, *Confidential Assets from Lattice Lookup Arguments*, is lattice-based and relies on MSIS, MLWE and LWE with binary errors.

For each construction, this repository holds the paper and, where available, a machine-checked formalization of its security proofs.

## Constructions

| Construction | Assumptions | Status | Paper | Formal verification |
|---|---|---|---|---|
| Lattice-based (Confidential Assets from Lattice Lookup Arguments) | MSIS, MLWE, LWE with binary errors | Paper and security proofs | [`calla.pdf`](calla.pdf) | [`formal-verification/`](formal-verification) |

## Lattice-based CALLA

### Highlights

- **Compact.** A transaction with one input and two outputs takes **13.9 KB**, or **16.3 KB** with hidden assets. Each extra output adds about 0.7 KB (1 KB with assets). This is 2 to 25 times smaller than earlier lattice-based confidential transaction schemes.
- **Small commitments.** Every amount is committed with **167 bytes** (241 bytes together with its asset), and the commitment is statistically binding.
- **Fast to verify.** Verification takes **3 to 17 ms** for up to 32 outputs on a laptop (Apple M3 Pro, single thread).
- **Hidden assets.** Lattice-based CALLA is, to our knowledge, the first post-quantum confidential assets scheme. A proof hides how many assets a transaction carries and which inputs and outputs share one.
- **Machine-checked.** The security proofs are formalized in Lean 4, with no `sorry` and no project axioms.

### How small?

<p align="center">
  <img src="assets/size-vs-outputs.svg" width="760" alt="Transaction size against the number of outputs, log scale. CALLA grows from 13.9 to 33.7 KB (one asset) and from 16.3 to 46.3 KB (hidden assets); MatRiCT reaches 852 KB, Gao et al. 447 KB, MatRiCT+ 326 KB, SMILE 166 KB and classical Liquid 138 KB at 32 outputs.">
</p>
<p align="center"><sub>Size of a transaction with one input (proof and all commitments). From six outputs on, CALLA with hidden assets is smaller than the classical, not quantum-safe, confidential assets of Liquid.</sub></p>

| Scheme | Post-quantum | Size, 1 → 2 | Size, 1 → 32 | Verify, 1 → 2 | Verify, 1 → 32 | Security (bits) |
|---|:---:|---:|---:|---:|---:|---:|
| Liquid today (Borromean + asset surjection) | ✗ | 8.7 KB | 137.6 KB | 3.9 ms | 64.8 ms | 128 |
| SMILE | ✓ | 26.4 KB | 165.9 KB | 0.4 ms | 2.3 ms | 98 |
| MatRiCT+ | ✓ | 52.4 KB | 325.7 KB | 0.4 ms | 2.2 ms | 89 |
| Gao et al. | ✓ | 74.3 KB | 446.9 KB | 2.3 ms | 8.7 ms | 101 |
| MatRiCT | ✓ | 100.9 KB | 852.0 KB | 4.3 ms | 40.6 ms | ≤ 93 |
| **CALLA**, one asset | ✓ | **13.9 KB** | **33.7 KB** | 3.3 ms | 10.5 ms | **≥ 128** |
| **CALLA**, hidden assets | ✓ | **16.3 KB** | **46.3 KB** | 4.0 ms | 16.6 ms | **≥ 128** |

### How it works

This construction builds on the lattice-based proof system **LNP22** of Lyubashevsky, Nguyen and Plançon (CRYPTO 2022) and adds three ideas.

1. **Truncated commitments.** Each amount is encoded into a 167-byte commitment outside the proof, which is binding even against unbounded adversaries. Its opening is proven inside LNP22 as a few linear constraints.
2. **Lookup arguments.** We extend LNP22 with two new kinds of constraints, checked by a single **sum-check**: every limb of an amount lies in a small table (a range check without bit decompositions), and sums of public table functions take public values (the commitment openings).
3. **One equation for all assets.** Every amount is multiplied by a random weight derived from its asset, so a single equation checks the balance of every asset at once, without revealing which entries share one.

<p align="center">
  <img src="assets/lookups.svg" width="760" alt="Left: a projection collects witness coefficients into a column z, each entry of which must lie in a small table. Right: public functions are applied to the entries of z and must sum to a public value H.">
</p>
<p align="center"><sub>The two lookup constraints: (a) every entry of the projected witness lies in a small table; (b) public functions of the entries sum to a public value.</sub></p>

### Security and formal verification

We prove that the lattice-based construction is correct, sound and confidential, in the classical random oracle model, assuming MSIS, MLWE and LWE with binary errors.
The proof goes through a generic construction: a binding and hiding commitment together with a zero-knowledge argument of knowledge yields a secure confidential assets scheme.

<p align="center">
  <img src="assets/security-roadmap.svg" width="560" alt="Proof roadmap: LNP22 is a zero-knowledge argument of knowledge; with the lookup argument and asset weights it gives an argument of knowledge for the arithmetized relation; with the arithmetization, one for the confidential assets relation; with the binding and hiding of the truncated commitment, CALLA is correct, sound and confidential.">
</p>
<p align="center"><sub>How the security of CALLA is established. Numbers refer to the paper.</sub></p>

The [`formal-verification`](formal-verification) folder machine-checks this argument in Lean 4, on top of [VCV-io](https://github.com/Verified-zkEVM/VCV-io) `v4.32.2`. It covers every layer of the proof: the generic theorem, the truncated commitment, the arithmetization, LNP22 (with rejection sampling and an explicit rewinding extractor), the sum-check and lookup arguments, the confidential assets protocol and the Fiat–Shamir transform.

- There is no `sorry` and no project axiom: the headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- Hardness enters through explicit reductions to MSIS, MLWE and LWE.
- A few assumptions stay explicit hypotheses of the theorems, among them LNP22's projection lemma (which is not used in CALLA) and the numeric conditions on the parameters. The folder's [README](formal-verification/README.md) lists them and maps every result of the paper to its Lean theorem.

To check the proofs:

```bash
cd formal-verification
lake exe cache get    # prebuilt Mathlib
./scripts/check.sh    # build, check for sorry/admit/axioms, audit the axioms
```

## Repository layout

| Path | Contents |
|---|---|
| [`calla.pdf`](calla.pdf) | The paper on the lattice-based construction |
| [`formal-verification/`](formal-verification) | Lean 4 formalization of the lattice-based construction's security proofs |
| [`assets/`](assets) | Logo and figures of this README |

## Citation

To cite the lattice-based construction:

```bibtex
@misc{CALLA,
  author       = {Dmytro Zakharov and Mykyta Redko and Viktoriia Balatska and Yevhen Hrubiian},
  title        = {{CALLA}: Confidential Assets from Lattice Lookup Arguments},
  howpublished = {Cryptology {ePrint} Archive, Paper 2026/XXXX},
  year         = {2026},
  url          = {https://eprint.iacr.org/2026/XXXX}
}
```

<p align="center"><sub>Developed at <a href="https://blockstream.com">Blockstream Research</a>.</sub></p>
