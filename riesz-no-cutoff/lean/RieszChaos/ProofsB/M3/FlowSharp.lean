module

public import RieszChaos.ProofsB.M3.FlowSharpForce

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ContDiff Interval

/-- After subtracting free transport, the position has velocity jets of
orders one through three bounded by a constant times elapsed time squared. -/
theorem mthree_flow_position_remainder
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ 3 → ∀ x v,
        ‖iteratedFDeriv ℝ k (fun w => (Φ (s+u) s (x,w)).1 - (x + u • w)) v‖ ≤ C * u^2 := by
  obtain ⟨C, hC, hforce⟩ := mthree_flow_force_slice hα hf hΦ
  obtain ⟨hVcd, -, hVc⟩ :=
    mthree_flow_slice hα hf hΦ (m := 3) (by omega) (ContinuousLinearMap.snd ℝ Pos Pos)
  refine ⟨C, hC, ?_⟩
  intro s hs u hu k hk hk₃ x v
  let V := fun r w => (Φ (s+r) s (x,w)).2
  let R := fun r w => V r w - w
  let A := fun r w => rieszField α f (s+r) (Φ (s+r) s (x,w)).1
  obtain ⟨hAcd, hAc, hAb⟩ := hforce s hs u hu x
  have hs' : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hf.hT.le hs
  have ht (r : ℝ) (hr : r ∈ Icc 0 u) : s+r ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 hr.1, add_le_add hs.2 (hr.2.trans hu.2)⟩
  have hcdV (r : ℝ) (hr : r ∈ Icc 0 u) : ContDiff ℝ 3 (V r) := hVcd _ (ht r hr) _ hs' x
  have hcV (j : ℕ) (hj : j ≤ 3) : ContinuousOn (fun p : ℝ × Pos =>
      iteratedFDeriv ℝ j (V p.1) p.2) (Icc 0 u ×ˢ univ) := by
    have hc := mthree_flow_time_slice hs hu x (G := fun t a z =>
      iteratedFDeriv ℝ j (fun w => (Φ t a (z.1,w)).2) z.2) (hVc j hj)
    rw [continuousOn_iff_continuous_domRestrict]
    let L : (Icc (0 : ℝ) u ×ˢ (univ : Set Pos) : Set (ℝ × Pos)) → Icc (0 : ℝ) u × Pos :=
      fun p => (⟨p.1.1,p.2.1⟩,p.1.2)
    have hL : Continuous L := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
    exact hc.comp hL
  have hcR (j : ℕ) (hj : j ≤ 3) : ContinuousOn (fun p : ℝ × Pos =>
      iteratedFDeriv ℝ j (R p.1) p.2) (Icc 0 u ×ˢ univ) := by
    have hI : Continuous (fun p : ℝ × Pos => iteratedFDeriv ℝ j id p.2) :=
      ((contDiff_id : ContDiff ℝ 3 (id : Pos → Pos)).continuous_iteratedFDeriv
        (by exact_mod_cast hj)).comp continuous_snd
    refine ((hcV j hj).sub hI.continuousOn).congr (fun p hp => ?_)
    exact iteratedFDeriv_sub_apply ((hcdV p.1 hp.1).of_le (by exact_mod_cast hj)).contDiffAt
      contDiffAt_id
  have htimeA (w : Pos) : ContinuousOn (fun r => A r w) (Icc 0 u) := by
    have h := (hAc 0 (Nat.zero_le _)).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr,mem_univ w⟩)
    refine ((continuousMultilinearCurryFin0 ℝ Pos Pos).continuous.comp_continuousOn h).congr
      (fun r _ => ?_)
    simp [iteratedFDeriv_zero_eq_comp, A, V]
  have htimeV (w : Pos) : ContinuousOn (fun r => V r w) (Icc 0 u) := by
    have h := (hcV 0 (Nat.zero_le _)).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr,mem_univ w⟩)
    refine ((continuousMultilinearCurryFin0 ℝ Pos Pos).continuous.comp_continuousOn h).congr
      (fun r _ => ?_)
    simp [iteratedFDeriv_zero_eq_comp, A, V]
  have hRbd (r : ℝ) (hr : r ∈ Icc 0 u) (w : Pos) :
      ‖iteratedFDeriv ℝ k (R r) w‖ ≤ C * u := by
    have hsub : Icc (0 : ℝ) r ⊆ Icc 0 u := Icc_subset_Icc_right hr.2
    have hEq (a : Pos) : R r a = (0 : Pos) + ∫ τ in (0 : ℝ)..r, A τ a := by
      have he := independentPath_velocity_eq_integral hΦ.characteristics hs hf.hT.le hr.1
        (hr.2.trans hu.2) (x,a) ((htimeA a).mono hsub)
      change V r a = a + ∫ τ in (0 : ℝ)..r, A τ a at he
      rw [show R r a = V r a - a from rfl, he]
      abel
    have hnorm := mthree_flow_integral_norm hk₃ hr.1 (B := fun _ => (0 : Pos)) contDiff_const
      hEq (fun t ht => hAcd t (hsub ht))
      (fun j hj => (hAc j hj).mono (fun p hp => ⟨hsub hp.1,hp.2⟩))
      (fun t ht w => hAb k hk₃ t (hsub ht) w) w
    have hnorm' : ‖iteratedFDeriv ℝ k (R r) w‖ ≤ C * r := by
      simpa [iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (0 : Pos)] using hnorm
    exact hnorm'.trans (mul_le_mul_of_nonneg_left hr.2 hC)
  have hEq (w : Pos) : (Φ (s+u) s (x,w)).1 - (x + u • w) =
      (0 : Pos) + ∫ r in (0 : ℝ)..u, R r w := by
    have he := independentPath_position_eq_integral hΦ.characteristics hs hf.hT.le hu.1 hu.2 (x,w)
    change (Φ (s+u) s (x,w)).1 = x + ∫ r in (0 : ℝ)..u, V r w at he
    rw [he, show (fun r => R r w) = fun r => V r w - w from rfl,
      intervalIntegral.integral_sub ((htimeV w).intervalIntegrable_of_Icc hu.1)
        (intervalIntegrable_const (c := w)), intervalIntegral.integral_const, sub_zero]
    abel
  have hnorm := mthree_flow_integral_norm hk₃ hu.1 (B := fun _ => (0 : Pos)) contDiff_const
    hEq (fun r hr => (hcdV r hr).sub contDiff_id) hcR hRbd v
  simpa [iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (0 : Pos), pow_two, mul_assoc] using hnorm

/-- The first velocity derivative of the position has leading term
`u • id`. Its second and third velocity derivatives are quadratic in time. -/
theorem mthree_flow_position_sharp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x v,
      let X := fun w => (Φ (s+u) s (x,w)).1
      ‖fderiv ℝ X v - u • ContinuousLinearMap.id ℝ Pos‖ ≤ C * u^2 ∧
      (∀ k, 2 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k X v‖ ≤ C * u^2) := by
  obtain ⟨C, hC, hbd⟩ := mthree_flow_position_remainder hα hf hΦ
  obtain ⟨hXcd, -, -⟩ :=
    mthree_flow_slice hα hf hΦ (m := 3) (by omega) (ContinuousLinearMap.fst ℝ Pos Pos)
  refine ⟨C, hC, ?_⟩
  intro s hs u hu x v
  dsimp only
  let X := fun w => (Φ (s+u) s (x,w)).1
  let B := fun w : Pos => x + u • w
  let L := u • ContinuousLinearMap.id ℝ Pos
  have ht : s+u ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu.2⟩
  have hs' : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hf.hT.le hs
  have hX : ContDiff ℝ 3 X := hXcd _ ht _ hs' x
  have hB : ContDiff ℝ 3 B := contDiff_const.add L.contDiff
  have hB' (w : Pos) : HasFDerivAt B L w := L.hasFDerivAt.const_add x
  constructor
  · have h := hbd s hs u hu 1 le_rfl (by omega) x v
    change ‖iteratedFDeriv ℝ 1 (X - B) v‖ ≤ _ at h
    rw [norm_iteratedFDeriv_one, fderiv_sub
      (hX.differentiable (by norm_num) v) (hB' v).differentiableAt, (hB' v).fderiv] at h
    exact h
  · intro k hk hk₃
    have h := hbd s hs u hu k (by omega) hk₃ x v
    change ‖iteratedFDeriv ℝ k (X - B) v‖ ≤ _ at h
    have hz : iteratedFDeriv ℝ k B v = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        show fderiv ℝ B = fun _ => L from funext fun w => (hB' w).fderiv,
        iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
      exact map_zero _
    rw [iteratedFDeriv_sub_apply (hX.of_le (by exact_mod_cast hk₃)).contDiffAt
      (hB.of_le (by exact_mod_cast hk₃)).contDiffAt, hz, sub_zero] at h
    exact h

end RieszChaos.ProofsB
