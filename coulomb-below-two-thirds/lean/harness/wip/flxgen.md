# Flux general class: table (worktree $S/swp/coulomb-below-two-thirds/lean, ChaosF/Final/Proofs)

Input class: `Cls : (ℝ → Phase → ℝ) → Prop`, with `hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f`. Old names keep ChaosData statements
(corollaries, `hf.toBaseData`); BaseData versions carry the suffix `_base`.

| module | theorem | needed form | status |
|---|---|---|---|
| FluxDefs | flx_MainG, flx_IntG, flx_FixG, flx_F5StmtG, flx_F6StmtG, flx_F7StmtG | Cls-statements; old defs = G with Cls := ChaosData (`*_iff`, Iff.rfl) | done |
| FluxHes | flx_HessG, flx_HessStmt_iff | Hessian bound is an input of the general theorem | done (flx_hessian unchanged) |
| FluxLoc | flx_F5_ofG (hH : flx_HessG), dens lemmas on BaseData | flx_F5_of, flx_F5_proof kept (corollaries) | done |
| FluxF6 | flx_F6_excess | BaseData | done (Gen.Defs import added) |
| FluxF6B | flx_F6_proofG, flx_marg_kl_base + corollary flx_marg_kl, flx_prob_base + corollary | MainG, F5G inputs | done |
| FluxF7L1 | flx_slice_int, flx_rt_*, flx_KL_fst, flx_L1 on BaseData | BaseData | done |
| FluxF7 | flx_F7_proofG (MainG, F5G, F6G) | corollary flx_F7_proof | done |
| FluxRep | flx_F12_proofG (F6G, Cls) | corollary flx_F12_proof | done |
| FluxDual | fld_*, flx_F3_of_bound on BaseData | BaseData | done |
| FluxF3 | flx_F3_proofG (F6G) | corollary flx_F3_proof | done |
| FluxInt | fi_E_bound (field_derivatives j=0) etc. on BaseData; flx_F4_proofG (IntG, B-bound on Cls) | corollaries fi_E_bound, fi_gapZ_meas, fi_gap_le (used outside) | done |
| FluxEqA, FluxEqB | BaseData; fe_good_ae_base + corollary | BaseData | done |
| FluxEq | fe_* on BaseData; flx_F8_proofG (F6G) | corollary flx_F8_proof; fe_flux_meas/fe_fluxField_eq/fe_int_first corollaries | done |
| TagCore | tag_productLaw_probB (BaseData), tag_productLaw_prob corollary | - | done |
| FluxTop | main_flux_ofG (Cls, hCls, hH, hM, hI, hF), main_flux_of corollary | Extras uses main_flux_of | done |
| FluxFix, FluxFixA, FluxIntg, FluxIntgA | ChaosData kept; call fi_* / fin_dens_chaos through corollaries or `.toBaseData` | - | compile |
| SgfPh5 | sgp_slice_* on BaseData | BaseData (uses smooth, density_derivatives, probability) | done |
| SgfQ | sgf_quadG (Cls, hCls, sgf_MainG, sgf_MargKLG, sgf_SupG), sgf_quad corollary | no score bound needed | done |
| SgaDefs, SgaIF, SgaLem, SgaMain, SgaIB, SgaIA... | sga_signed_flux_generalG | weak bound (G-form of main_weak) + sgaFlxMainG, sgaQuadG | see report |

Score bound check: the signed chain (SgfPh1-5, SgfQ) uses only density facts (positivity, probability, density_derivatives,
smooth, pad_pos): no ‖score‖ bound. The flux chain needs the score only in flx_Hess (FluxHes*), which is an input (flx_HessG).
