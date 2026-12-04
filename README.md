# Normal abelian subgroups of order 7^6 in finite 7-groups

Maxwell Koegler, Aaditya Sharma, Tyson Maddox · [PDF](Koegler_Sharma_Maddox_Kourovka_21-51_p7_n6.pdf) · source: `main.tex`

Problem 21.51 of the Kourovka Notebook, posed by Glauberman, asks when a finite p-group with an abelian subgroup of order p^n must also have a *normal* one. Building on the recent framework of Gong, Chen and Li for p = 5, this paper settles p = 7, n = 6.

## Checking the work

The proof is complete without computer assistance. As an independent safeguard, every finite lemma it uses was also checked by exact computation over the field with 7 elements, several times over, by separately written programs:

- `scripts/`: the original checks (Lemmas 3.2–3.5 and the label lemma);
- `referee/`, `referee/ref2/`, `referee/ref3/`: checks written from scratch by three independent referees;
- `verify3/`: a further independent re-verification, with negative controls.

Each script uses only the Python 3 standard library and runs in seconds; the `.out` and `out_*.txt` files are the outputs of our runs. The paper's appendix describes what each one checks.

The proof was developed with substantial AI assistance and checked by independent AI referees and exact computation, as described in the paper's acknowledgements. It hasn't yet been checked by an independent human expert, so corrections and questions are very welcome: open an issue or email the addresses in the paper.

## Citing and license

Please cite the Zenodo record (DOI to be added here once posted). The paper is licensed under CC BY 4.0 and the code under the MIT License; see `LICENSE`.
