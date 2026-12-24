# Kernel axiom audit

Lean reported dependencies for 44 distinct declarations in 42 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `StiffnessLimit.all_states_strain_class` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.bulk_obeys_law` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.bulk_with_radiation_obeys_law` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_band_lower` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_band_upper` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_coulomb` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_coulomb_radiation` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_pair` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_stiff` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_stiff_isothermal` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_stiff_matter` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_stiff_one_sided` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_two` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.cor_two_sharp` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.equilibrium_virial` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.free_energy_jointly_concave` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.gas_with_radiation_exponent` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.ideal_gas_curve` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.law_iff_stiffness_limit` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.matter_obeys_law` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.matter_with_addition_obeys_law` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.matter_with_radiation_obeys_law` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.nonrelativistic_bounded_below` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.nonrelativistic_coulomb_finite` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.one_ninth_electron_proton` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.one_ninth_is_best` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.prop_best` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.prove_spectralTheorem` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.radiation_and_crystal_reach_limit` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.shear_equality` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.sqrt_strain` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.star_frequency_exists` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.star_mode` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.star_uniform` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.star_virial` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.states_of_every_entropy_exist` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.stiffness_integrable` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.thm_concave` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.thm_shear` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.thm_shear_nonrelativistic` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.thm_star` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.witness_matter` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.witness_shear` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `StiffnessLimit.witness_star` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
