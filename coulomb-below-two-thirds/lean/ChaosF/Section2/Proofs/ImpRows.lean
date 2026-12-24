module

public import ChaosF.Section2.Proofs.ImpAll

/-! # Part F, Section 2: the clamped time, row bounds and the near-field mass (file ImpRows)

Helper prefix `ro_`.  `ro_cl a b u` clamps the time `u` to the step `[a, b]`; it is continuous, takes values in
`uIcc a b`, and is the identity on `uIcc a b`.  `ro_rows`: the rows of the exterior force, evaluated at the clamped
time, are measurable and bounded by `N^5`.  `ro_near`: the mass of the difference of two cut-off kernels under the
mark law, transported by the reference flow, is at most `C r`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

/-- The clamp of the time `u` to the step `[a, b]`. -/
def ro_cl (a b u : ℝ) : ℝ := max (min a b) (min (max a b) u)

lemma ro_cont (a b : ℝ) : Continuous (fun u => ro_cl a b u) := by
  unfold ro_cl
  exact continuous_const.max (continuous_const.min continuous_id)

lemma ro_mem_uIcc (a b u : ℝ) : ro_cl a b u ∈ uIcc a b := by
  have h1 : min a b ≤ ro_cl a b u := le_max_left _ _
  have h2 : ro_cl a b u ≤ max a b := max_le min_le_max (min_le_left _ _)
  exact ⟨h1, h2⟩

/-- The clamp is the identity on `uIcc a b`. -/
lemma ro_id {a b u : ℝ} (hu : u ∈ uIcc a b) : ro_cl a b u = u := by
  have hu' : min a b ≤ u ∧ u ≤ max a b := hu
  unfold ro_cl
  rw [min_eq_right hu'.2, max_eq_right hu'.1]

/-- The clamp written with the inner minimum in the order used by `ib_E_cont`. -/
lemma ro_eq (a b u : ℝ) : ro_cl a b u = max (min a b) (min u (max a b)) := by
  unfold ro_cl
  rw [min_comm (max a b) u]

lemma ro_mem_Icc {T a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (u : ℝ) :
    ro_cl a b u ∈ Icc (0 : ℝ) T := by
  obtain ⟨h1, h2⟩ := iu_minmax_mem ha hb
  have hr := ro_mem_uIcc a b u
  have hr' : min a b ≤ ro_cl a b u ∧ ro_cl a b u ≤ max a b := hr
  exact ⟨le_trans h1.1 hr'.1, le_trans hr'.2 h2.2⟩

/-- Joint continuity of `(u, z) ↦ φ (ro u) a z`. -/
lemma ro_joint {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (hpad : 0 < pad) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    Continuous (fun p : ℝ × Phase => φ (ro_cl a b p.1) a p.2) := by
  have hg : Continuous (fun p : ℝ × Phase => (ro_cl a b p.1, a, p.2)) :=
    Continuous.prodMk ((ro_cont a b).comp continuous_fst) (continuous_const.prodMk continuous_snd)
  have hs : ∀ p : ℝ × Phase, (ro_cl a b p.1, a, p.2) ∈
      paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase)) := fun p =>
    ⟨iv_mem hpad (ro_mem_Icc ha hb p.1), iv_mem hpad ha, Set.mem_univ _⟩
  exact hφ.joint_continuous.comp_continuous hg hs

lemma ro_phi_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (hpad : 0 < pad) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (z : Phase) :
    Continuous (fun u => φ (ro_cl a b u) a z) :=
  (ro_joint hφ hpad ha hb).comp (Continuous.prodMk continuous_id continuous_const)

/-- The mean field along the clamped time is continuous. -/
lemma ro_E_cont {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (z : Phase) :
    Continuous (fun u => E f (ro_cl a b u) (φ (ro_cl a b u) a z).1) := by
  have h := ib_E_cont hf hφ (iv_mem hf.pad_pos ha) (iv_mem hf.pad_pos ha) (iv_mem hf.pad_pos hb) z
  simp only [ro_eq]
  exact h

/-- The mean field is bounded by `Cf` on the padded window. -/
lemma ro_E_bound {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖E f t x‖ ≤ Cf := by
  have h := hf.field_score_derivatives t ht (x, 0) 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h

/-- The row of the exterior force is bounded by `16 N² + 2 Cf` on the clamped time, for `N⁻¹ ≤ d`. -/
lemma ro_row_arith {N : ℕ} (hN : 2 ≤ N) {d Cf : ℝ} (hd : 0 < d) (hdN : (N : ℝ)⁻¹ ≤ d) (hCf : 0 ≤ Cf) :
    (N : ℝ) * ((N : ℝ)⁻¹ * (16 / d ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) ≤ 16 * (N : ℝ) ^ 2 + 2 * Cf := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hd1 : d⁻¹ ≤ N := by
    calc d⁻¹ ≤ ((N : ℝ)⁻¹)⁻¹ := inv_anti₀ (by positivity) hdN
      _ = N := inv_inv _
  have hsq : 16 / d ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by
    have e : 16 / d ^ 2 = 16 * (d⁻¹) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hd.le) hd1 2) (by norm_num)
  have hN1 : (N : ℝ) * ((N : ℝ) - 1)⁻¹ ≤ 2 := by
    rw [mul_inv_le_iff₀ hpos]; linarith
  have e1 : (N : ℝ) * ((N : ℝ)⁻¹ * (16 / d ^ 2)) = 16 / d ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have e2 : (N : ℝ) * (((N : ℝ) - 1)⁻¹ * Cf) = ((N : ℝ) * ((N : ℝ) - 1)⁻¹) * Cf := by ring
  have h2 : ((N : ℝ) * ((N : ℝ) - 1)⁻¹) * Cf ≤ 2 * Cf := mul_le_mul_of_nonneg_right hN1 hCf
  rw [mul_add, e1, e2]
  linarith

/-- The terminal row is bounded by `32 N²`, for `N⁻¹ ≤ d`. -/
lemma ro_term_arith {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 0 < d) (hdN : (N : ℝ)⁻¹ ≤ d) :
    (N : ℝ) * (2 * ((N : ℝ)⁻¹ * (16 / d ^ 2))) ≤ 32 * (N : ℝ) ^ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hd1 : d⁻¹ ≤ N := by
    calc d⁻¹ ≤ ((N : ℝ)⁻¹)⁻¹ := inv_anti₀ (by positivity) hdN
      _ = N := inv_inv _
  have hsq : 16 / d ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by
    have e : 16 / d ^ 2 = 16 * (d⁻¹) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hd.le) hd1 2) (by norm_num)
  have e0 : (N : ℝ) * ((N : ℝ)⁻¹ * (16 / d ^ 2)) = 16 / d ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have e1 : (N : ℝ) * (2 * ((N : ℝ)⁻¹ * (16 / d ^ 2))) = 2 * (16 / d ^ 2) := by
    rw [show (N : ℝ) * (2 * ((N : ℝ)⁻¹ * (16 / d ^ 2))) = 2 * ((N : ℝ) * ((N : ℝ)⁻¹ * (16 / d ^ 2))) by ring, e0]
  rw [e1]
  nlinarith

/-- Cube bound used for the threshold: `N^5 ≥ 16 N² + 2 Cf` and `N^5 ≥ 32 N²` once `32 + 2 Cf ≤ N`. -/
lemma ro_pow5 {N : ℕ} (hN : 1 ≤ N) {Cf : ℝ} (hCf : 0 ≤ Cf) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) :
    16 * (N : ℝ) ^ 2 + 2 * Cf ≤ (N : ℝ) ^ 5 ∧ 32 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hN1 (by norm_num)
  have h5 : (N : ℝ) ^ 5 = (N : ℝ) ^ 2 * (N : ℝ) ^ 3 := by ring
  have hsq0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hA : 32 + 2 * Cf ≤ (N : ℝ) ^ 3 := le_trans hbig h3
  rw [h5]
  constructor
  · nlinarith
  · nlinarith

/-- Measurability in the clamped time of the row of the exterior force. -/
lemma ro_row_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    {ε d : ℝ} (hε : 0 < ε) {N : ℕ} (Z : Fin N → Phase) (S : Finset (Fin N)) (i : Fin N) :
    Measurable (fun u => outRow (outForce χ ζ ε d) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i) := by
  unfold outRow
  refine Finset.measurable_sum _ fun k _ => ?_
  have hc1 : Continuous (fun u => (φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1) :=
    (continuous_fst.comp (ro_phi_cont hφ hf.pad_pos ha hb (Z i))).sub
      (continuous_fst.comp (ro_phi_cont hφ hf.pad_pos ha hb (Z k)))
  have hK : Measurable (fun u => outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)) :=
    (xt_out_meas hχ hζ hε d).comp hc1.measurable
  have hE : Measurable (fun u => E f (ro_cl a b u) (φ (ro_cl a b u) a (Z i)).1) :=
    (ro_E_cont hf hφ ha hb (Z i)).measurable
  exact (hK.const_smul (charge N)).sub (hE.const_smul (((N : ℝ) - 1)⁻¹))

/-- Joint measurability of the terminal kernel in `(u, z')`. -/
lemma ro_term_F_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    {ε d ℓ : ℝ} (hε : 0 < ε) {N : ℕ} (z : Phase) :
    Measurable (fun p : ℝ × Phase => if ℓ < ‖(φ b a z).1 - (φ b a p.2).1‖ then
      (charge N • outForce χ ζ ε d ((φ (ro_cl a b p.1) a z).1 - (φ (ro_cl a b p.1) a p.2).1)) else 0) := by
  have hpad := hf.pad_pos
  have hcz : Continuous (fun w : Phase => φ b a w) :=
    ir_cont_z hφ (iv_mem hpad ha) (iv_mem hpad hb)
  have hset : MeasurableSet {p : ℝ × Phase | ℓ < ‖(φ b a z).1 - (φ b a p.2).1‖} :=
    measurableSet_lt measurable_const
      ((continuous_const.sub (continuous_fst.comp (hcz.comp continuous_snd))).norm).measurable
  have hc1 : Continuous (fun p : ℝ × Phase => (φ (ro_cl a b p.1) a z).1 - (φ (ro_cl a b p.1) a p.2).1) :=
    (continuous_fst.comp ((ro_phi_cont hφ hpad ha hb z).comp continuous_fst)).sub
      (continuous_fst.comp (ro_joint hφ hpad ha hb))
  have hval : Measurable (fun p : ℝ × Phase => charge N • outForce χ ζ ε d
      ((φ (ro_cl a b p.1) a z).1 - (φ (ro_cl a b p.1) a p.2).1)) :=
    ((xt_out_meas hχ hζ hε d).comp hc1.measurable).const_smul (charge N)
  exact Measurable.ite hset hval measurable_const

/-- Measurability in the clamped time of the terminal row. -/
lemma ro_term_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    {ε d ℓ : ℝ} (hε : 0 < ε) {N : ℕ} (Z : Fin N → Phase) (S : Finset (Fin N)) (i : Fin N) :
    Measurable (fun u => outRowTerminal (outForce χ ζ ε d) f φ a b ℓ (ro_cl a b u) Z S i) := by
  have hpad := hf.pad_pos
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a (iv_mem hpad ha)).1
  have hF := ro_term_F_meas hχ hζ hf hφ ha hb (d := d) (ℓ := ℓ) hε (N := N) (Z i)
  have hint : Measurable (fun u => ∫ z', (if ℓ < ‖(φ b a (Z i)).1 - (φ b a z').1‖ then
      (charge N • outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a z').1)) else 0)
      ∂(RepulsiveChaos.markLaw f a)) := by
    have hsm := hF.stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := RepulsiveChaos.markLaw f a)).measurable
  have hk : ∀ k : Fin N, Measurable (fun u => if ℓ < ‖(φ b a (Z i)).1 - (φ b a (Z k)).1‖ then
      (charge N • outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)) else 0) := by
    intro k
    have hc1k : Continuous (fun u => (φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1) :=
      (continuous_fst.comp (ro_phi_cont hφ hpad ha hb (Z i))).sub
        (continuous_fst.comp (ro_phi_cont hφ hpad ha hb (Z k)))
    have hval : Measurable (fun u => charge N • outForce χ ζ ε d
        ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)) :=
      ((xt_out_meas hχ hζ hε d).comp hc1k.measurable).const_smul (charge N)
    exact Measurable.ite (MeasurableSet.const _) hval measurable_const
  show Measurable (fun u => ∑ k ∈ S.erase i, ((if ℓ < ‖(φ b a (Z i)).1 - (φ b a (Z k)).1‖ then
      (charge N • outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)) else 0)
      - ∫ z', (if ℓ < ‖(φ b a (Z i)).1 - (φ b a z').1‖ then
      (charge N • outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a z').1)) else 0)
      ∂(RepulsiveChaos.markLaw f a)))
  exact Finset.measurable_sum (S.erase i) fun k _ => (hk k).sub hint

/-- A kernel value `if c then charge N • K v else 0` is bounded by `N⁻¹ · 16 / d²`. -/
lemma ro_ite_bound {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {N : ℕ} (hN : 0 < N) (c : Prop) [Decidable c] (v : Pos) :
    ‖(if c then (charge N • outForce χ ζ ε d v) else 0)‖ ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  split_ifs
  · rw [norm_smul, iv_charge, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN')]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd v).2 (inv_nonneg.2 hN'.le)
  · rw [norm_zero]; positivity

/-- The row of the exterior force is bounded by `N^5` on the clamped time. -/
lemma ro_row_bound {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) {N : ℕ} (hN : 2 ≤ N)
    (hdN : (N : ℝ)⁻¹ ≤ d) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (u : ℝ) (Z : Fin N → Phase) (S : Finset (Fin N))
    (i : Fin N) (hu : u ∈ paddedWindow T pad) :
    ‖outRow (outForce χ ζ ε d) f u (fun j => Z j) S i‖ ≤ (N : ℝ) ^ 5 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm : ∀ k ∈ S.erase i, ‖charge N • outForce χ ζ ε d ((Z i).1 - (Z k).1)
      - ((N : ℝ) - 1)⁻¹ • E f u (Z i).1‖ ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf := by
    intro k _
    have h1 : ‖charge N • outForce χ ζ ε d ((Z i).1 - (Z k).1)‖ ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) := by
      rw [norm_smul, iv_charge, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
      exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 (inv_nonneg.2 hN0.le)
    have hE : ‖E f u (Z i).1‖ ≤ Cf := ro_E_bound hf hu _
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h2 : ‖((N : ℝ) - 1)⁻¹ • E f u (Z i).1‖ ≤ ((N : ℝ) - 1)⁻¹ * Cf := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN1)]
      exact mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hN1.le)
    exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
  have hcard : ((S.erase i).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (S.erase i)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hB0 : 0 ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf := by
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have := hf.C_pos.le
    positivity
  unfold outRow
  calc ‖∑ k ∈ S.erase i, (charge N • outForce χ ζ ε d ((Z i).1 - (Z k).1)
          - ((N : ℝ) - 1)⁻¹ • E f u (Z i).1)‖
      ≤ ∑ k ∈ S.erase i, ‖charge N • outForce χ ζ ε d ((Z i).1 - (Z k).1)
          - ((N : ℝ) - 1)⁻¹ • E f u (Z i).1‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S.erase i, ((N : ℝ)⁻¹ * (16 / d ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) :=
        Finset.sum_le_sum hterm
    _ = ((S.erase i).card : ℝ) * ((N : ℝ)⁻¹ * (16 / d ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (16 / d ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) :=
        mul_le_mul_of_nonneg_right hcard hB0
    _ ≤ 16 * (N : ℝ) ^ 2 + 2 * Cf := ro_row_arith hN hd hdN hf.C_pos.le
    _ ≤ (N : ℝ) ^ 5 := (ro_pow5 (by omega) hf.C_pos.le hbig).1

/-- The terminal row is bounded by `N^5` on the clamped time. -/
lemma imp_term_bound {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T)
    {ε d ℓ : ℝ} (hε : 0 < ε) (hd : 0 < d) {N : ℕ} (hN : 2 ≤ N)
    (hdN : (N : ℝ)⁻¹ ≤ d) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (u : ℝ) (Z : Fin N → Phase) (S : Finset (Fin N))
    (i : Fin N) :
    ‖outRowTerminal (outForce χ ζ ε d) f φ a b ℓ u Z S i‖ ≤ (N : ℝ) ^ 5 := by
  have hpad := hf.pad_pos
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a (iv_mem hpad ha)).1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set B : ℝ := (N : ℝ)⁻¹ * (16 / d ^ 2) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hU : ∀ z z' : Phase, ‖(if ℓ < ‖(φ b a z).1 - (φ b a z').1‖ then
      charge N • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1) else 0)‖ ≤ B := by
    intro z z'
    exact ro_ite_bound hχ hζ hε hd (N := N) (by omega) _ _
  have hint : ‖∫ z', (if ℓ < ‖(φ b a (Z i)).1 - (φ b a z').1‖ then
      charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a z').1) else 0) ∂(RepulsiveChaos.markLaw f a)‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := RepulsiveChaos.markLaw f a) (C := B)
      (ae_of_all _ fun z' => hU (Z i) z')
    simpa using h
  show ‖∑ k ∈ S.erase i, ((if ℓ < ‖(φ b a (Z i)).1 - (φ b a (Z k)).1‖ then
      charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) else 0)
      - ∫ z', (if ℓ < ‖(φ b a (Z i)).1 - (φ b a z').1‖ then
      charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a z').1) else 0) ∂(RepulsiveChaos.markLaw f a))‖ ≤ (N : ℝ) ^ 5
  have hterm : ∀ k ∈ S.erase i, ‖((if ℓ < ‖(φ b a (Z i)).1 - (φ b a (Z k)).1‖ then
      charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) else 0)
      - ∫ z', (if ℓ < ‖(φ b a (Z i)).1 - (φ b a z').1‖ then
      charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a z').1) else 0) ∂(RepulsiveChaos.markLaw f a))‖ ≤ 2 * B := by
    intro k _
    exact le_trans (norm_sub_le _ _) (by linarith [hU (Z i) (Z k), hint])
  have hcard : ((S.erase i).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (S.erase i)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc ‖∑ k ∈ S.erase i, _‖ ≤ ∑ k ∈ S.erase i, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S.erase i, 2 * B := Finset.sum_le_sum hterm
    _ = ((S.erase i).card : ℝ) * (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ 32 * (N : ℝ) ^ 2 := by rw [hB]; exact ro_term_arith hN hd hdN
    _ ≤ (N : ℝ) ^ 5 := (ro_pow5 (by omega) hf.C_pos.le hbig).2

lemma ro_psi_cont (y : ℝ) : Continuous (in_psi y) := by
  unfold in_psi
  fun_prop

lemma ro_psi_int {μ : Measure Phase} [IsFiniteMeasure μ] (y : ℝ) (x : Pos) :
    Integrable (fun w : Phase => in_psi y (x - w.1)) μ :=
  Integrable.of_bound ((((ro_psi_cont y).comp (continuous_const.sub continuous_fst))).measurable.aestronglyMeasurable) 1
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (in_psi_nonneg _ _)]
      unfold in_psi
      exact min_le_left _ _)

lemma ro_alg (y ρ B : ℝ) (hy : 0 < y) : 2 * ((y ^ 2)⁻¹ * (ρ * (4 * y) ^ 3 * B)) = 128 * ρ * B * y := by
  field_simp
  ring

/-- Near-field mass: the difference of two cut-off kernels, integrated against the mark law of `a`
and transported to `u`, is at most `C r`. The constant depends only on the data `Cf`, `cf`. -/
theorem ro_near {T pad Cf cf : ℝ} (hCf : 0 < Cf) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
      {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ},
      a ∈ paddedWindow T pad → u ∈ paddedWindow T pad → ∀ {ε d r : ℝ}, 0 < ε → 0 < d → d ≤ r →
      ε ≤ d / 16 → ε ≤ r / 16 → ∀ x : Pos,
      ∫ z', ‖outForce χ ζ ε d (x - (φ u a z').1) - outForce χ ζ ε r (x - (φ u a z').1)‖
        ∂(RepulsiveChaos.markLaw f a) ≤ C * r := by
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
  have hB : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    positivity
  refine ⟨128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1, by positivity, ?_⟩
  intro f hf φ hφ a u ha hu ε d r hε hd hdr hεd hεr x
  have hpad := hf.pad_pos
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f u) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive u hu).1
  have hr : 0 < r := lt_of_lt_of_le hd hdr
  obtain ⟨hJ1, hJ2⟩ := iu_J hd hdr
  set J := ⌈Real.logb 2 (r / d)⌉₊ with hJdef
  have hJy : r / 4 ≤ in_y d J := by unfold in_y; linarith
  have hpt : ∀ w : Phase, ‖outForce χ ζ ε d (x - w.1) - outForce χ ζ ε r (x - w.1)‖ ≤
      2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) (x - w.1) :=
    fun w => in_kern_le hχ hζ hε hd hdr hεd hεr J hJy (x - w.1)
  have hgm : Measurable (fun w : Phase => ‖outForce χ ζ ε d (x - w.1) - outForce χ ζ ε r (x - w.1)‖) := by
    have hc : Measurable (fun w : Phase => x - w.1) := (continuous_const.sub continuous_fst).measurable
    exact (((xt_out_meas hχ hζ hε d).comp hc).sub ((xt_out_meas hχ hζ hε r).comp hc)).norm
  have hHint : Integrable (fun w : Phase => 2 * ∑ j ∈ Finset.range (J + 1),
      (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) (x - w.1)) (RepulsiveChaos.markLaw f u) :=
    (integrable_finsetSum _ fun j _ => (ro_psi_int (in_y d j) x).const_mul _).const_mul 2
  have hHeq : ∫ w, 2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) (x - w.1)
      ∂(RepulsiveChaos.markLaw f u) =
      2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ *
        ∫ w, in_psi (in_y d j) (x - w.1) ∂(RepulsiveChaos.markLaw f u) := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (ro_psi_int (in_y d j) x).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hbd : ∀ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ *
      ∫ w, in_psi (in_y d j) (x - w.1) ∂(RepulsiveChaos.markLaw f u) ≤
      (in_y d j ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * in_y d j) ^ 3 * RepulsiveChaos.ballVol) := by
    intro j _
    have hyj : 0 < in_y d j := by unfold in_y; positivity
    exact mul_le_mul_of_nonneg_left (in_ball hf hu x hyj) (inv_nonneg.2 (sq_nonneg _))
  have hsum : ∑ j ∈ Finset.range (J + 1), 2 * ((in_y d j ^ 2)⁻¹ *
      (RepulsiveChaos.rhoBound Cf cf * (4 * in_y d j) ^ 3 * RepulsiveChaos.ballVol)) =
      128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * ∑ j ∈ Finset.range (J + 1), in_y d j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hyj : 0 < in_y d j := by unfold in_y; positivity
    rw [ro_alg _ _ _ hyj]
  have hsy : ∑ j ∈ Finset.range (J + 1), in_y d j ≤ 2 ^ J * d / 2 := in_sum_y d hd.le J
  have hfin : 128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * ∑ j ∈ Finset.range (J + 1), in_y d j
      ≤ 128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * r := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hC : 0 ≤ RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol := mul_nonneg hρ hB
  calc ∫ z', ‖outForce χ ζ ε d (x - (φ u a z').1) - outForce χ ζ ε r (x - (φ u a z').1)‖
        ∂(RepulsiveChaos.markLaw f a)
      = ∫ w, ‖outForce χ ζ ε d (x - w.1) - outForce χ ζ ε r (x - w.1)‖ ∂(RepulsiveChaos.markLaw f u) :=
        im_transport hf hφ ha hu hgm
    _ ≤ ∫ w, 2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) (x - w.1)
        ∂(RepulsiveChaos.markLaw f u) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) hHint (ae_of_all _ hpt)
    _ = 2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ *
        ∫ w, in_psi (in_y d j) (x - w.1) ∂(RepulsiveChaos.markLaw f u) := hHeq
    _ ≤ 2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ *
        (RepulsiveChaos.rhoBound Cf cf * (4 * in_y d j) ^ 3 * RepulsiveChaos.ballVol) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum hbd
    _ = ∑ j ∈ Finset.range (J + 1), 2 * ((in_y d j ^ 2)⁻¹ *
        (RepulsiveChaos.rhoBound Cf cf * (4 * in_y d j) ^ 3 * RepulsiveChaos.ballVol)) := by
        rw [Finset.mul_sum]
    _ = 128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * ∑ j ∈ Finset.range (J + 1), in_y d j := hsum
    _ ≤ 128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * r := hfin
    _ ≤ (128 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1) * r := by nlinarith

/-- The rows of the exterior force at the clamped time are measurable and bounded by `N^5`, with a
threshold `N₀` uniform in the flow, the field and the cut-off exponent `β`. -/
theorem ro_rows {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ} :
    ∃ N₀ : ℕ, ∀ {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
      {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {β : ℝ}, BetaRange β →
      ∀ {N : ℕ}, N₀ ≤ N → 2 ≤ N → ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
      ∀ {d : ℝ}, (N : ℝ)⁻¹ ≤ d → d ≤ 1 → coreRadius β N ≤ d / 16 →
      ∀ (ℓ : ℝ) (Z : Fin N → Phase) (S : Finset (Fin N)) (i : Fin N),
        (Measurable (fun u => outRow (outForce χ ζ (coreRadius β N) d) f (ro_cl a b u)
            (fun j => φ (ro_cl a b u) a (Z j)) S i) ∧
          ∀ u, ‖outRow (outForce χ ζ (coreRadius β N) d) f (ro_cl a b u)
            (fun j => φ (ro_cl a b u) a (Z j)) S i‖ ≤ (N : ℝ) ^ 5) ∧
        (Measurable (fun u => outRowTerminal (outForce χ ζ (coreRadius β N) d) f φ a b ℓ (ro_cl a b u) Z S i) ∧
          ∀ u, ‖outRowTerminal (outForce χ ζ (coreRadius β N) d) f φ a b ℓ (ro_cl a b u) Z S i‖ ≤ (N : ℝ) ^ 5) := by
  refine ⟨⌈32 + 2 * Cf⌉₊ + 2, ?_⟩
  intro f hf φ hφ β _hβ N hN2 hN a b ha hb d hdN _hd1 hdr ℓ Z S i
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < d := lt_of_lt_of_le (inv_pos.2 hN0) hdN
  have hε : 0 < coreRadius β N := by unfold coreRadius; positivity
  have hεd : coreRadius β N ≤ d / 16 := hdr
  have hbig : 32 + 2 * Cf ≤ (N : ℝ) := by
    have h1 : (⌈32 + 2 * Cf⌉₊ : ℝ) ≤ N := by exact_mod_cast (show ⌈32 + 2 * Cf⌉₊ ≤ N by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hpad := hf.pad_pos
  have hu : ∀ u, ro_cl a b u ∈ paddedWindow T pad := fun u => iv_mem hpad (ro_mem_Icc ha hb u)
  have A1 := ro_row_meas hχ hζ hf hφ ha hb (d := d) hε Z S i
  have A2 := ro_term_meas hχ hζ hf hφ ha hb (d := d) (ℓ := ℓ) hε Z S i
  have A3 : ∀ u, ‖outRow (outForce χ ζ (coreRadius β N) d) f (ro_cl a b u)
      (fun j => φ (ro_cl a b u) a (Z j)) S i‖ ≤ (N : ℝ) ^ 5 := fun u =>
    ro_row_bound hχ hζ hf (d := d) hε hd hN hdN hbig (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i (hu u)
  have A4 : ∀ u, ‖outRowTerminal (outForce χ ζ (coreRadius β N) d) f φ a b ℓ (ro_cl a b u) Z S i‖ ≤ (N : ℝ) ^ 5 :=
    fun u => imp_term_bound hχ hζ hf (d := d) (ℓ := ℓ) ha hε hd hN hdN hbig (ro_cl a b u) Z S i
  exact ⟨⟨A1, A3⟩, A2, A4⟩

end ChaosF.Proofs
