module

public import RieszChaos.ProofsB.Cut.SourceKernel
public import RieszChaos.ProofsB.Cut.TriMarked
public import RieszChaos.ProofsB.Cut.RepSymTrunc

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set
open scoped ENNReal Topology

/-- The logarithmic derivatives of the mixture give a uniform radial
majorant for every predicted pair, including outside the good event. -/
theorem cut_mix_raw_radial_of_bound (D : CutTrial) {η L : ℝ} (hL : 0 ≤ L)
    (H : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ‖D.a N t z‖ ≤ L*(N:ℝ)^η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (u : ℝ),
        ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C * (N:ℝ)^η) *
          cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with hr | hr <;> norm_num [hr, scalesRowSubcritical, scalesRowCoulomb]
  have hl : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [H,hl.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (1:ℕ)] with N H hR hN
  intro s n i j Z u
  let t := flowClamp D.T (s+u)
  let z := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
  let w := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
  have ht : t ∈ profileTimeInterval D.T := flowClamp_mem D.hT _
  have hM : ‖D.a N t z - D.a N t w‖ ≤ (2*L)*(N:ℝ)^η := by
    exact (norm_sub_le _ _).trans (by linarith [H t ht z,H t ht w])
  have h := cut_source_kernel_radial D N t z w hN
    (by linarith [show signRstar D.row N ≤ 1/2 from hR]) hM
  change _ ≤ _ * cut_tree_radial (signRstar D.row N) D.row.d (position z-position w)
  refine h.trans (mul_le_mul' le_rfl ?_)
  by_cases hy : (position z-position w) ∈ {y : Pos | signA D.row N < ‖y‖}
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    exact zero_le

/-- A crude global bound controls contributions from the exceptional set. -/
theorem cut_mix_raw_amplitude_of_bound (D : CutTrial) {η L : ℝ} (hL : 0 ≤ L)
    (H : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ‖D.a N t z‖ ≤ L*(N:ℝ)^η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (u : ℝ),
        |cut_raw D n N s i j u Z| ≤ C * (N:ℝ)^(η+(D.row.a:ℝ)*D.α) := by
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s n i j Z u
  have h := cut_repeat_sym_amplitude (a := fun t => D.a N (flowClamp D.T t))
    D.hα D.row D.hrow D.hχ D.flow n s hN i j u
    (Cψ := L*(N:ℝ)^η) (by positivity) Z (fun z _ => H _ (flowClamp_mem D.hT _) z)
  refine h.trans_eq ?_
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signA lengthScale
  rw [← Real.rpow_mul hn.le, show -(D.row.a:ℝ)*(-D.α) = (D.row.a:ℝ)*D.α by ring,
    Real.rpow_add hn]
  ring

theorem cut_mix_marked_local_of_bound (D : CutTrial) {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (H : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ‖D.a N t z‖ ≤ L*(N:ℝ)^η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ n : ℕ, 0 < n → ∀ (i j : Fin N) (Z : Config N), i ≠ j →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C * (N : ℝ)^η) *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  obtain ⟨C,hC,H⟩ := cut_mix_raw_radial_of_bound D hL H
  refine ⟨η,hη,le_rfl,C,hC,?_⟩
  filter_upwards [H] with N H
  exact fun s _ n _ i j Z _ _ u _ => H s n i j Z u

end RieszChaos.ProofsB
