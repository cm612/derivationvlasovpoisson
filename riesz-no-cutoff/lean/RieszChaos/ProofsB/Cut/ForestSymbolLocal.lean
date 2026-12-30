module

public import RieszChaos.ProofsB.Cut.RepSymGood
public import RieszChaos.ProofsB.Cut.TriLocalSymbol
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem cut_visit_symbol_local (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ n : ℕ, 0 < n → ∀ (i j : Fin N) (Z : Config N), i ≠ j →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    let P := fun k => predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
    ‖D.a N (flowClamp D.T (s + u)) (P i) - D.a N (flowClamp D.T (s + u)) (P j)‖ ≤
      C * (N : ℝ)^η := by
  obtain ⟨τ,hτ,L,hL,htr⟩ := cut_repeat_sym_truncated_bounds D.hT ha D.hχ hη
  obtain ⟨B,hB,hphase⟩ := cut_repeat_sym_good_phase (flow := D.flow) D.hα hf D.hχ D.hrow D.hd
  let δ := min (τ/2) η
  have hδ : 0 < δ := lt_min (by positivity) hη
  have hd : δ < τ := (min_le_left _ _).trans_lt (by linarith)
  have ht : Tendsto (fun N : ℕ => B * (N:ℝ)^(δ-τ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
  refine ⟨δ,hδ,min_le_right _ _,2*L,by positivity,?_⟩
  filter_upwards [hphase,ht.eventually (Iic_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)]
    with N H hsmall hN
  intro s hs n hn i j Z hij hz u hu P
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hsm : B * (N:ℝ)^δ ≤ (N:ℝ)^τ := by
    have h := mul_le_mul_of_nonneg_right (show B * (N:ℝ)^(δ-τ) ≤ 1 from hsmall)
      (Real.rpow_nonneg hn'.le τ)
    rwa [mul_assoc,← Real.rpow_add hn',sub_add_cancel,one_mul] at h
  have hval (k : Fin N) (hk : k = i ∨ k = j) :
      ‖D.a N (flowClamp D.T (s + u)) (P k)‖ ≤ L * (N:ℝ)^η := by
    have hp : phaseNorm (P k) ≤ (N:ℝ)^τ := (H s hs n hn i j k Z hij hk hz.1 u hu).trans
      ((mul_le_mul_of_nonneg_left (hz.2 k).le hB).trans hsm)
    have h := (htr N hN).2.1 (s+u) (P k)
    rw [heq N]
    simpa only [mthree_truncated_symbol_one D.hχ (Real.rpow_pos_of_pos hn' τ) _ hp] using h
  exact (norm_sub_le _ _).trans ((add_le_add (hval i (Or.inl rfl))
    (hval j (Or.inr rfl))).trans_eq (by ring))

theorem cut_visit_symbol_radial (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ n : ℕ, 0 < n → ∀ (i j : Fin N) (Z : Config N), i ≠ j →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C * (N : ℝ)^η) *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  obtain ⟨δ,hδ,hle,C,hC,H⟩ := cut_visit_symbol_local D hf ha heq hη
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with hr | hr <;> norm_num [hr, scalesRowSubcritical, scalesRowCoulomb]
  have hrLim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨δ,hδ,hle,C,hC,?_⟩
  filter_upwards [H,hrLim.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (1:ℕ)] with N H hR hN
  intro s hs n hn i j Z hij hz u hu
  have hr : 2 * signRstar D.row N ≤ 1 := by
    have : signRstar D.row N ≤ 1/2 := hR
    linarith
  exact cut_tri_raw_local D n N s i j u Z hN hr (by positivity) (H s hs n hn i j Z hij hz u hu)

end RieszChaos.ProofsB
