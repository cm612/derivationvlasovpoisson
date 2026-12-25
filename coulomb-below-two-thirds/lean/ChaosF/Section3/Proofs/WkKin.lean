module

public import ChaosF.Section3.Proofs.WkRow

/-! # Part F, kinetic incidence in the units (prefix `wk_`)

`∫ ∑_{i<j} 1_{r ≤ u} min(|w|², |w|) ≤ C L u J²`: the slow pairs, and dyadic shells of the speed (`III:eq:fast`). -/

@[expose] public section

namespace ChaosF.Proofs

open RepulsiveChaos MeasureTheory Set Finset
open scoped ENNReal
open Classical

variable [ProfileFamily]

theorem wk_kin (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → StressData p a → stressJ p a p.T < ⊤ →
    ∀ u : ℝ, 0 < u →
    (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
        (if relR a t i j ≤ u then min (‖relV a t i j‖ ^ 2) ‖relV a t i j‖ else 0)) ≤
      C * RepulsiveChaos.logScale p.N * u * stressJReal p a p.T ^ 2 := by
  obtain ⟨Cf, hCf, hfast⟩ := stress_line_fast
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(D / Real.log 2 + 3) * Cf, mul_pos (by
    have : 0 ≤ D / Real.log 2 := div_nonneg hD.le hlog2.le
    linarith) hCf, ?_⟩
  intro n p a hpD ha hJ u hu
  set L := RepulsiveChaos.logScale p.N with hLdef
  have hN2 : 2 ≤ p.N := ha.valid.1
  have hNr : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hN0 : (0:ℝ) < p.N := by linarith
  have hL1 : 1 ≤ L := pressure_logScale_one_le p ha.valid
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  have hND : (1:ℝ) ≤ (p.N:ℝ)^D := Real.one_le_rpow (by linarith) hD.le
  set X : ℝ := 2 * (p.N:ℝ)^D with hX
  have hX1 : 1 ≤ X := by linarith
  set M : ℕ := ⌈Real.logb 2 X⌉₊ with hM
  have h0 : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX1
  have hMpow : X ≤ 2^M := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).1 (Nat.le_ceil _)
  have hM1 : (M:ℝ) ≤ Real.logb 2 X + 1 := (Nat.ceil_lt_add_one h0).le
  have hMpow' : (2:ℝ)^M ≤ 2 * X := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hM1).trans_eq ?_
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    ring
  have hMle : (M:ℝ) + 1 ≤ (D / Real.log 2 + 3) * L := by
    have h2 : Real.logb 2 X = 1 + D / Real.log 2 * Real.log p.N := by
      rw [hX, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      unfold Real.logb
      rw [Real.log_rpow hN0]; ring
    have h3 : Real.log p.N ≤ L := by
      rw [hLdef]; unfold RepulsiveChaos.logScale
      exact Real.log_le_log hN0 (by linarith)
    have h4 : Real.logb 2 X ≤ 1 + D / Real.log 2 * L := by
      rw [h2]; linarith [mul_le_mul_of_nonneg_left h3 (div_nonneg hD.le hlog2.le)]
    calc (M:ℝ) + 1 ≤ D / Real.log 2 * L + 3 * L := by linarith
      _ = _ := by ring
  let sl : ℝ → ℝ → ℝ := fun r v => if r ≤ u ∧ v ≤ 1 then v^2 else 0
  let sh : ℕ → ℝ → ℝ → ℝ := fun m r v => if r ≤ u ∧ (2:ℝ)^(m+1)/2 < v ∧ v ≤ 2^(m+1) then v else 0
  let B : ℝ → ℝ := fun t => (∑ i, ∑ j ∈ Finset.Ioi i, sl (relR a t i j) ‖relV a t i j‖) +
    ∑ m ∈ Finset.range M, ∑ i, ∑ j ∈ Finset.Ioi i, sh m (relR a t i j) ‖relV a t i j‖
  have hsl : ∀ i j, IntegrableOn (fun t => (if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0)) (Icc 0 p.T) := by
    intro i j
    have hmsl : Measurable (fun z : ℝ × ℝ => if z.1 ≤ u ∧ |z.2| ≤ 1 then z.2^2 else 0) :=
      Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd.abs measurable_const)) (measurable_snd.pow_const 2) measurable_const
    have h := wk_int_pair ha.continuous_x ha.continuous_v (fun r v => if r ≤ u ∧ |v| ≤ 1 then v^2 else 0) hmsl 1 (fun r v _ => by
      split_ifs with h
      · rw [abs_of_nonneg (sq_nonneg v), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h.2
      · simp) i j
    simpa only [abs_norm] using h
  have hsh : ∀ m i j, IntegrableOn (fun t => sh m (relR a t i j) ‖relV a t i j‖) (Icc 0 p.T) := by
    intro m i j
    have hmsh : Measurable (fun z : ℝ × ℝ => sh m z.1 z.2) :=
      Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_const)))
        measurable_snd measurable_const
    refine wk_int_pair ha.continuous_x ha.continuous_v (sh m) hmsh (2^(m+1)) (fun r v _ => ?_) i j
    simp only [sh]
    split_ifs with h
    · have h1 : (0:ℝ) < 2^(m+1)/2 := by positivity
      rw [abs_of_pos (h1.trans h.2.1)]; exact h.2.2
    · rw [abs_zero]; positivity
  have hpt : ∀ t ∈ Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
      (if relR a t i j ≤ u then min (‖relV a t i j‖ ^ 2) ‖relV a t i j‖ else 0) ≤ B t := by
    intro t ht
    have hB : B t = ∑ i, ∑ j ∈ Finset.Ioi i, (sl (relR a t i j) ‖relV a t i j‖ +
        ∑ m ∈ Finset.range M, sh m (relR a t i j) ‖relV a t i j‖) := by
      simp only [B]
      rw [Finset.sum_comm (s := Finset.range M), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm (s := Finset.range M), ← Finset.sum_add_distrib]
    rw [hB]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    set v := ‖relV a t i j‖ with hv
    set r := relR a t i j with hr
    have hv0 : 0 ≤ v := norm_nonneg _
    have hsh0 : ∀ m ∈ Finset.range M, 0 ≤ sh m r v := by
      intro m _; simp only [sh]; split_ifs <;> first | exact le_rfl | exact hv0
    have hsl0 : 0 ≤ sl r v := by simp only [sl]; split_ifs <;> positivity
    split_ifs with hru
    swap
    · exact add_nonneg hsl0 (Finset.sum_nonneg hsh0)
    by_cases hv1 : v ≤ 1
    · refine (min_le_left _ _).trans ?_
      have : sl r v = v^2 := by simp only [sl]; rw [if_pos ⟨hru, hv1⟩]
      rw [this]; exact le_add_of_nonneg_right (Finset.sum_nonneg hsh0)
    · have hvmax : v ≤ 2^M := by
        have hbd : ∀ i' j' : Fin n, ‖a.v t i'‖ ≤ (p.N:ℝ)^D := by
          intro i' j'
          have h := ha.polyBound t ht i' j'
          rw [hpD] at h
          have h2 : (0:ℝ) ≤ relR a t i' j' := norm_nonneg _
          have h5 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
          linarith
        have h3 : ‖relV a t i j‖ ≤ ‖a.v t i‖ + ‖a.v t j‖ := norm_sub_le _ _
        have := hbd i j
        have := hbd j i
        exact le_trans (by rw [hv]; linarith) hMpow
      have hex : ∃ m : ℕ, v ≤ 2^m := ⟨M, hvmax⟩
      set m₀ := Nat.find hex with hm₀
      have hm₀M : m₀ ≤ M := Nat.find_min' hex hvmax
      have hup : v ≤ 2^m₀ := Nat.find_spec hex
      have hm1 : 1 ≤ m₀ := by
        rcases Nat.eq_zero_or_pos m₀ with h0' | h0'
        · rw [h0', pow_zero] at hup; exact absurd hup hv1
        · exact h0'
      have hlow := Nat.find_min hex (show m₀ - 1 < Nat.find hex by omega)
      have e : (2:ℝ)^(m₀ - 1 + 1) = 2^m₀ := by congr 1; omega
      have h1 : sh (m₀-1) r v = v := by
        simp only [sh]
        rw [if_pos]
        refine ⟨hru, ?_, e ▸ hup⟩
        rw [pow_succ, mul_div_assoc]; norm_num
        exact not_le.1 hlow
      refine (min_le_right _ _).trans ?_
      conv_lhs => rw [← h1]
      exact (Finset.single_le_sum hsh0 (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left hsl0)
  have hSl : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, sl (relR a t i j) ‖relV a t i j‖) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hsl i j))
  have hSh : ∀ m, IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, sh m (relR a t i j) ‖relV a t i j‖) (Icc 0 p.T) :=
    fun m => integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hsh m i j))
  have hSh' : IntegrableOn (fun t => ∑ m ∈ Finset.range M, ∑ i, ∑ j ∈ Finset.Ioi i, sh m (relR a t i j) ‖relV a t i j‖)
      (Icc 0 p.T) := integrable_finsetSum _ (fun m _ => hSh m)
  have hBint : IntegrableOn B (Icc 0 p.T) := hSl.add hSh'
  have hmono := integral_mono_of_nonneg (μ := volume.restrict (Icc 0 p.T))
    (Filter.Eventually.of_forall (fun t => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by
      show (0:ℝ) ≤ _
      split_ifs
      · exact le_min (sq_nonneg _) (norm_nonneg _)
      · exact le_rfl)))) hBint
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hpt))
  refine hmono.trans ?_
  have hIB : (∫ t in Icc 0 p.T, B t) = (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, sl (relR a t i j) ‖relV a t i j‖) +
      ∑ m ∈ Finset.range M, ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, sh m (relR a t i j) ‖relV a t i j‖ := by
    simp only [B]
    rw [integral_add hSl hSh']
    congr 1
    exact integral_finsetSum _ (fun m _ => hSh m)
  rw [hIB]
  obtain ⟨hslow, hshell, -⟩ := hfast p a ha p.T hTmem hJ
  have h1 := hslow u hu
  have h2 : ∀ m ∈ Finset.range M, (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, sh m (relR a t i j) ‖relV a t i j‖) ≤
      Cf * u * stressJReal p a p.T ^ 2 := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    refine hshell (2^(m+1)) ⟨m+1, rfl, one_le_pow₀ (by norm_num), ?_⟩ u hu
    rw [hpD]
    refine (pow_le_pow_right₀ (by norm_num) (show m+1 ≤ M by omega)).trans (hMpow'.trans ?_)
    rw [hX]; linarith
  refine (add_le_add h1 (Finset.sum_le_sum h2)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hZ : 0 ≤ Cf * u * stressJReal p a p.T ^ 2 := by positivity
  calc Cf * u * stressJReal p a p.T ^ 2 + (M:ℝ) * (Cf * u * stressJReal p a p.T ^ 2)
      = ((M:ℝ) + 1) * (Cf * u * stressJReal p a p.T ^ 2) := by ring
    _ ≤ ((D / Real.log 2 + 3) * L) * (Cf * u * stressJReal p a p.T ^ 2) := mul_le_mul_of_nonneg_right hMle hZ
    _ = _ := by ring

end ChaosF.Proofs
