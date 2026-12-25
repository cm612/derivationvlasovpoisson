module

public import ChaosF.Section9.Proofs.LngCSlowBound
public import ChaosF.Section9.Proofs.LngCSlowSource
public import ChaosF.Section9.Proofs.LngCSlowLevel
public import ChaosF.Section9.Proofs.LngCSlowGeometry
public import ChaosF.Section9.Proofs.LngCCapFam

/-! A fixed projection and a level bound from a single positive contact. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

lemma lngC_slow_witness {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (H : Entries N) (hD : S9.Physical D T pad f) (hH : IsHistory D H) (hN : 2 ≤ N)
    {n : ℕ} {t : ℝ} (hc : Current D H n t)
    {c C₁ : ℝ} {m : ℕ} (hA : (par D).Admissible N c C₁ m) (hL : 3 ≤ logScale N ^ 2)
    {σ τ U a : ℝ} (hσ : 0 ≤ σ) (hτ : τ ≤ t) (ha : 0 < a) (haH : a ≤ 2 * sc xT N)
    (hU : sc xr N / 4 ≤ U) (hb : sc xb N ≤ a * U)
    (hv : ∀ i u v, u ∈ Icc 0 t → v ∈ Icc 0 t → u < entry D H i →
      ‖(D.γ u i).2 - (D.bar v i).2‖ ≤ U/8)
    (hfree : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ sc xr N / 100)
    (e : cp_Lat) (j : Fin N) (hwit : ∃ r ∈ Icc σ τ, r < entry D H j ∧ ∃ i ∈ cur D H r,
      lngC_ShellContact D U r i j ∧ lngC_floor a (U/1000) (r - σ) e (D.γ r i).1 (D.γ r i).2) :
    ∃ d : Pos, ‖d‖ = 1 ∧ ∀ u ∈ Ioo σ τ, u < entry D H j → ∀ l,
      ‖Sparse.mark a σ u (D.γ u l) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) →
      U/4 ≤ inner ℝ d ((D.γ u l).2 - (D.γ u j).2) ∧ lngC_slow_k D H n u l ≤ 10*U := by
  obtain ⟨r,hr,he,i,_,⟨hx,hlo,hhi⟩,hf⟩ := hwit
  have hr' : r ∈ Icc 0 t := ⟨hσ.trans hr.1,hr.2.trans hτ⟩
  have hU0 : 0 < U := (div_pos (lngB_inh_enc_par_pos D hN).1 (by norm_num)).trans_le hU
  have hw : 0 < U/1000 := by positivity
  obtain ⟨d,hd,hproj⟩ := lngC_slow_projection ha hw le_rfl hf hlo
  refine ⟨d,hd,?_⟩
  intro u hu hj l hl
  have hu' : u ∈ Icc 0 t := ⟨hσ.trans hu.1.le,hu.2.le.trans hτ⟩
  refine ⟨hproj u (D.γ u l) _ hl (hv j u r hu' hr' hj), ?_⟩
  have ht := hc.2.2.1.trans hD.range.2
  have hvel : ‖(D.γ r i).2 - (D.γ r j).2‖ ≤ 3*U := by
    have ht' := hv j r r hr' hr' he
    rw [norm_sub_rev] at ht'
    exact (norm_sub_le_norm_sub_add_norm_sub _ (D.bar r j).2 _).trans
      ((add_le_add hhi ht').trans (by linarith))
  apply lngC_slow_level_near D H hH hD hN hc j (hu.2.trans_le hτ) hj hA hL hU
  exact lngC_slow_geometry ha haH hw le_rfl ⟨hσ,hr.1.trans (hr'.2.trans ht)⟩
    ⟨hr'.1,hr'.2.trans ht⟩ (q := D.γ r i) (j := D.γ r j) hf hl (hx.trans hb) hvel
    ((hfree r ⟨hr'.1,hr'.2.trans hc.2.2.1⟩ j he.le).trans (by linarith))

end ChaosF.Proofs
