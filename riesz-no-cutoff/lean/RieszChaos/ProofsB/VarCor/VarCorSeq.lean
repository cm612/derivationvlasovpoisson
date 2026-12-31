module

public import RieszChaos.ProofsB.VarCor.VarCorGauss
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Real.Sqrt

/-! # Subsequence and liminf tools for the consequences of `theo:pathloss` -/

@[expose] public section
open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

lemma vcor_log_pos {N : ℕ} (h : 2 ≤ N) : 0 < Real.log N := by
  apply Real.log_pos
  have : (2 : ℝ) ≤ N := by exact_mod_cast h
  linarith

lemma vcor_log_tendsto : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Filling the complement of a subsequence by a function converging to the same limit. -/
lemma vcor_fill_fin {φ : ℕ → ℕ} (hφ : StrictMono φ) {y z g : ℕ → ℝ} {L : ℝ}
    (hy : Tendsto (fun n => y (φ n)) atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 L))
    (hzr : ∀ N, N ∈ Set.range φ → z N = y N)
    (hzo : ∀ N, 2 ≤ N → N ∉ Set.range φ → z N = g N) :
    Tendsto z atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hy ε hε)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hg ε hε)
  rw [eventually_atTop]
  refine ⟨max (φ n0) (max N1 2), fun N hN => ?_⟩
  have h1 : φ n0 ≤ N := le_trans (le_max_left _ _) hN
  have h2 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h3 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  by_cases hr : N ∈ Set.range φ
  · obtain ⟨n, rfl⟩ := hr
    rw [hzr _ ⟨n, rfl⟩]
    exact hn0 n (hφ.le_iff_le.1 h1)
  · rw [hzo N h3 hr]
    exact hN1 N h2

/-- The analogue of `vcor_fill_fin` for divergence to `+∞`. -/
lemma vcor_fill_top {φ : ℕ → ℕ} (hφ : StrictMono φ) {y z g : ℕ → ℝ}
    (hy : Tendsto (fun n => y (φ n)) atTop atTop) (hg : Tendsto g atTop atTop)
    (hzr : ∀ N, N ∈ Set.range φ → z N = y N)
    (hzo : ∀ N, 2 ≤ N → N ∉ Set.range φ → z N = g N) :
    Tendsto z atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (tendsto_atTop.1 hy M)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (tendsto_atTop.1 hg M)
  rw [eventually_atTop]
  refine ⟨max (φ n0) (max N1 2), fun N hN => ?_⟩
  have h1 : φ n0 ≤ N := le_trans (le_max_left _ _) hN
  have h2 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h3 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  by_cases hr : N ∈ Set.range φ
  · obtain ⟨n, rfl⟩ := hr
    rw [hzr _ ⟨n, rfl⟩]
    exact hn0 n (hφ.le_iff_le.1 h1)
  · rw [hzo N h3 hr]
    exact hN1 N h2

lemma vcor_subseq_top {x : ℕ → ℝ} (hb : ∀ M : ℝ, ∃ᶠ N in atTop, M ≤ x N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => x (φ n)) atTop atTop := by
  obtain ⟨φ, hφ, hn⟩ :=
    Filter.extraction_forall_of_frequently (P := fun n k => (n : ℝ) ≤ x k) (fun n => hb n)
  exact ⟨φ, hφ, tendsto_atTop_mono (fun n => hn n) tendsto_natCast_atTop_atTop⟩

lemma vcor_subseq_fin {x : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (hηf : ∃ᶠ N in atTop, η ≤ x N)
    {M : ℝ} (hM : ∀ᶠ N in atTop, x N < M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℝ, η ≤ L ∧ Tendsto (fun n => x (φ n)) atTop (𝓝 L) := by
  obtain ⟨ψ, hψ, hηψ⟩ := Filter.extraction_forall_of_frequently (P := fun _ k => η ≤ x k)
    (fun _ => hηf)
  have hw : ∀ n, min (x (ψ n)) (max M η) ∈ Icc η (max M η) := fun n =>
    ⟨le_min (hηψ n) (le_max_right _ _), min_le_right _ _⟩
  obtain ⟨a, -, φ', hφ', hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc η (max M η)) hw
  have hηa : η ≤ a := ge_of_tendsto hlim (Eventually.of_forall fun n => (hw (φ' n)).1)
  refine ⟨fun n => ψ (φ' n), hψ.comp hφ', a, hηa, ?_⟩
  have hcomp : Tendsto (fun n => ψ (φ' n)) atTop atTop :=
    hψ.tendsto_atTop.comp hφ'.tendsto_atTop
  have hev : ∀ᶠ n in atTop, x (ψ (φ' n)) < max M η :=
    hcomp.eventually (hM.mono fun N h => lt_of_lt_of_le h (le_max_left _ _))
  refine Tendsto.congr' ?_ hlim
  filter_upwards [hev] with n hn
  exact min_eq_left hn.le

/-- Subsequence extraction: either `x` has a positive finite limit along a subsequence, or
`x` tends to infinity along a subsequence. -/
lemma vcor_subseq_all {x : ℕ → ℝ} (hx0 : ∀ N, 0 ≤ x N) (hx : ¬ Tendsto x atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ L : ℝ, 0 < L ∧ Tendsto (fun n => x (φ n)) atTop (𝓝 L)) ∨
        Tendsto (fun n => x (φ n)) atTop atTop) := by
  by_cases hb : ∀ M : ℝ, ∃ᶠ N in atTop, M ≤ x N
  · obtain ⟨φ, hφ, hlim⟩ := vcor_subseq_top hb
    exact ⟨φ, hφ, Or.inr hlim⟩
  · push_neg at hb
    obtain ⟨M, hM⟩ := hb
    have hη : ∃ η : ℝ, 0 < η ∧ ∃ᶠ N in atTop, η ≤ x N := by
      by_contra hcon
      push_neg at hcon
      apply hx
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hcon ε hε] with N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx0 N)]
      exact hN
    obtain ⟨η, hηpos, hηf⟩ := hη
    obtain ⟨φ, hφ, L, hLη, hlim⟩ := vcor_subseq_fin hηpos hηf hM
    exact ⟨φ, hφ, Or.inl ⟨L, lt_of_lt_of_le hηpos hLη, hlim⟩⟩

lemma vcor_fill_seq_fin {t : ℕ → ℝ} (ht : ∀ N, 0 < t N) (ht0 : Tendsto t atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun n => t (φ n) * Real.log (φ n : ℝ)) atTop (𝓝 L)) :
    ∃ s : ℕ → ℝ, (∀ N, 0 < s N) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => s N * Real.log (N : ℝ)) atTop (𝓝 L) ∧
      (∀ N, N ∈ Set.range φ → s N = t N) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ N, s N =
      if N ∈ Set.range φ then t N else if 2 ≤ N then L / Real.log N else 1 :=
    ⟨fun N => if N ∈ Set.range φ then t N else if 2 ≤ N then L / Real.log N else 1,
      fun N => rfl⟩
  have hr : ∀ N, N ∈ Set.range φ → s N = t N := fun N h => by rw [hs, if_pos h]
  have ho : ∀ N, 2 ≤ N → N ∉ Set.range φ → s N = L / Real.log N := fun N h2 h => by
    rw [hs, if_neg h, if_pos h2]
  have hpos : ∀ N, 0 < s N := by
    intro N
    rw [hs]
    split_ifs with h1 h2
    · exact ht N
    · exact div_pos hL (vcor_log_pos h2)
    · exact one_pos
  refine ⟨s, hpos, ?_, ?_, hr⟩
  · exact vcor_fill_fin hφ (y := t) (g := fun N => L / Real.log N) (L := 0)
      (ht0.comp hφ.tendsto_atTop) (tendsto_const_nhds.div_atTop vcor_log_tendsto)
      (fun N h => hr N h) (fun N h2 h => ho N h2 h)
  · refine vcor_fill_fin hφ (y := fun N => t N * Real.log N) (g := fun _ => L) (L := L)
      hlim tendsto_const_nhds (fun N h => by simp only [hr N h]) ?_
    intro N h2 h
    simp only [ho N h2 h]
    exact div_mul_cancel₀ L (vcor_log_pos h2).ne'

lemma vcor_fill_seq_top {t : ℕ → ℝ} (ht : ∀ N, 0 < t N) (ht0 : Tendsto t atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => t (φ n) * Real.log (φ n : ℝ)) atTop atTop) :
    ∃ s : ℕ → ℝ, (∀ N, 0 < s N) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => s N * Real.log (N : ℝ)) atTop atTop ∧
      (∀ N, N ∈ Set.range φ → s N = t N) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ N, s N =
      if N ∈ Set.range φ then t N else if 2 ≤ N then (Real.sqrt (Real.log N))⁻¹ else 1 :=
    ⟨fun N => if N ∈ Set.range φ then t N else if 2 ≤ N then (Real.sqrt (Real.log N))⁻¹ else 1,
      fun N => rfl⟩
  have hr : ∀ N, N ∈ Set.range φ → s N = t N := fun N h => by rw [hs, if_pos h]
  have ho : ∀ N, 2 ≤ N → N ∉ Set.range φ → s N = (Real.sqrt (Real.log N))⁻¹ :=
    fun N h2 h => by rw [hs, if_neg h, if_pos h2]
  have hpos : ∀ N, 0 < s N := by
    intro N
    rw [hs]
    split_ifs with h1 h2
    · exact ht N
    · exact inv_pos.2 (Real.sqrt_pos.2 (vcor_log_pos h2))
    · exact one_pos
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (Real.log N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp vcor_log_tendsto
  refine ⟨s, hpos, ?_, ?_, hr⟩
  · exact vcor_fill_fin hφ (y := t) (g := fun N => (Real.sqrt (Real.log N))⁻¹) (L := 0)
      (ht0.comp hφ.tendsto_atTop) (tendsto_inv_atTop_zero.comp hsq)
      (fun N h => hr N h) (fun N h2 h => ho N h2 h)
  · refine vcor_fill_top hφ (y := fun N => t N * Real.log N) (g := fun N => Real.sqrt (Real.log N))
      hlim hsq (fun N h => by simp only [hr N h]) ?_
    intro N h2 h
    simp only [ho N h2 h]
    have hl := vcor_log_pos h2
    rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.2 hl).ne']
    exact (Real.mul_self_sqrt hl.le).symm

lemma vcor_liminf_contra {b : ℕ → ℝ} (hb0 : ∀ N, 0 ≤ b N) {κ : ℝ} (hκ : 0 < κ)
    (hlim : κ ≤ Filter.liminf b atTop) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hbφ : Tendsto (fun n => b (φ n)) atTop (𝓝 0)) : False := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop b := Filter.isBoundedUnder_of ⟨0, fun N => hb0 N⟩
  have hev : ∀ᶠ N in atTop, κ / 2 < b N := eventually_lt_of_lt_liminf (by linarith) hbdd
  have hev2 : ∀ᶠ n in atTop, κ / 2 < b (φ n) := hφ.eventually hev
  have hsmall : ∀ᶠ n in atTop, b (φ n) < κ / 2 :=
    (tendsto_order.1 hbφ).2 (κ / 2) (by linarith)
  obtain ⟨n, h1, h2⟩ := (hev2.and hsmall).exists
  linarith

/-- The generic contradiction: a family of nonnegative functionals `Fu u N` with
`Fu u N (t N) → 0` for every `u > 0`, and the lower bound of the liminf along full sequences
on every nondegenerate limit, cannot hold when `t N log N` does not tend to zero. -/
lemma vcor_contra {t : ℕ → ℝ} (ht : ∀ N, 0 < t N) (ht0 : Tendsto t atTop (𝓝 0))
    (hx : ¬ Tendsto (fun N : ℕ => t N * Real.log N) atTop (𝓝 0))
    {Fu : ℝ → ℕ → ℝ → ℝ} (hF0 : ∀ u N s, 0 ≤ Fu u N s)
    (hFt : ∀ u, 0 < u → Tendsto (fun N => Fu u N (t N)) atTop (𝓝 0))
    (hlow : ∀ s : ℕ → ℝ, (∀ N, 0 < s N) → Tendsto s atTop (𝓝 0) → ∀ lam : WithTop ℝ, 0 < lam →
      Tendsto (fun N : ℕ => ((s N * Real.log N : ℝ) : WithTop ℝ)) atTop (𝓝 lam) →
      ∃ u : ℝ, 0 < u ∧ ∃ κ : ℝ, 0 < κ ∧ κ ≤ Filter.liminf (fun N => Fu u N (s N)) atTop) :
    False := by
  have hx0 : ∀ N, 0 ≤ t N * Real.log N := fun N =>
    mul_nonneg (ht N).le (Real.log_natCast_nonneg N)
  obtain ⟨φ, hφ, hcase⟩ := vcor_subseq_all (x := fun N => t N * Real.log N) hx0 hx
  obtain ⟨lam, hlam, s, hs0, hst, hsl, hsφ⟩ : ∃ lam : WithTop ℝ, 0 < lam ∧ ∃ s : ℕ → ℝ,
      (∀ N, 0 < s N) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ((s N * Real.log N : ℝ) : WithTop ℝ)) atTop (𝓝 lam) ∧
      (∀ N, N ∈ Set.range φ → s N = t N) := by
    rcases hcase with ⟨L, hL, hlim⟩ | hlim
    · obtain ⟨s, hs0, hst, hsl, hsφ⟩ := vcor_fill_seq_fin ht ht0 hφ hL hlim
      refine ⟨(L : WithTop ℝ), by exact_mod_cast hL, s, hs0, hst, ?_, hsφ⟩
      exact (WithTop.continuous_coe.tendsto L).comp hsl
    · obtain ⟨s, hs0, hst, hsl, hsφ⟩ := vcor_fill_seq_top ht ht0 hφ hlim
      refine ⟨⊤, by simp, s, hs0, hst, ?_, hsφ⟩
      exact (WithTop.tendsto_coe_atTop (ι := ℝ)).comp hsl
  obtain ⟨u, hu, κ, hκ, hκle⟩ := hlow s hs0 hst lam hlam hsl
  have hbφ : Tendsto (fun n => Fu u (φ n) (s (φ n))) atTop (𝓝 0) :=
    Tendsto.congr (fun n => by rw [hsφ (φ n) ⟨n, rfl⟩]; rfl)
      ((hFt u hu).comp hφ.tendsto_atTop)
  exact vcor_liminf_contra (b := fun N => Fu u N (s N)) (fun N => hF0 u N (s N)) hκ hκle
    hφ.tendsto_atTop hbφ

/-- The finite-`u` positivity of the path-maximum right side at a finite positive `λ`. -/
lemma vcor_pathmax_exists_u {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ∃ u : ℝ, 0 < u ∧ 0 < pathLossPathMaxLower a u (L : WithTop ℝ) := by
  have hA : 0 < a * Real.sqrt L := mul_pos ha (Real.sqrt_pos.2 hL)
  set A := a * Real.sqrt L with hAdef
  let g : ℝ → ℝ := fun u => standardNormalCDF (A - u / (2 * A)) -
    Real.exp u * standardNormalCDF (-A - u / (2 * A))
  have hg : Continuous g := by
    apply Continuous.sub
    · exact vcor_phi_continuous.comp (by fun_prop)
    · apply Continuous.mul Real.continuous_exp
      exact vcor_phi_continuous.comp (by fun_prop)
  have hg0 : 0 < g 0 := by
    simp only [g, zero_div, sub_zero, Real.exp_zero, one_mul]
    exact vcor_gap_pos hA
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < g u := (hg.tendsto 0).eventually (lt_mem_nhds hg0)
  obtain ⟨u, hu1, hu2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u)).exists
  refine ⟨u, hu2, ?_⟩
  exact hu1

lemma vcor_pm_pos {a : ℝ} (ha : 0 < a) {lam : WithTop ℝ} (hlam : 0 < lam) :
    ∃ u : ℝ, 0 < u ∧ 0 < pathLossPathMaxLower a u lam := by
  induction lam using WithTop.recTopCoe with
  | top => exact ⟨1, one_pos, one_pos⟩
  | coe L =>
    have hL : 0 < L := by exact_mod_cast hlam
    exact vcor_pathmax_exists_u ha hL

lemma vcor_tv_lam_pos {a : ℝ} (ha : 0 < a) {lam : WithTop ℝ} (hlam : 0 < lam) :
    0 < pathLossTVLower a lam := by
  induction lam using WithTop.recTopCoe with
  | top => exact one_pos
  | coe L =>
    have hL : 0 < L := by exact_mod_cast hlam
    exact vcor_tv_pos (mul_pos ha (Real.sqrt_pos.2 hL))

end RieszChaos.ProofsB
