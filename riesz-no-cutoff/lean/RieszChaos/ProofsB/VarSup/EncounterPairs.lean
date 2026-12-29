module

public import RieszChaos.ProofsB.VarSup.EncounterMany
public import RieszChaos.ProofsB.VarSup.EncounterPerturb
public import RieszChaos.ProofsB.VarSup.EncounterSigned

/-! # Distinct buffered pairs at the smallest scale -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Metric Set

private theorem encounter_count_scale {Q W T t A F n m : ℝ}
    (hQ : 0 ≤ Q) (hW : 0 < W) (ht : T/2 ≤ t) (hF : 0 < F) (hm : 0 < m)
    (hc : Q*W*t/40*(A/m)^2 ≤ n*(F^2*W)*(1/m)^12) :
    Q*T*A^2/(80*F^2)*m^10 ≤ n := by
  apply le_of_mul_le_mul_right _ (show 0 < F^2 * W * (1/m)^12 by positivity)
  calc
    _ = Q*W*(T/2)/40*(A/m)^2 := by field_simp; ring
    _ ≤ Q*W*t/40*(A/m)^2 := by gcongr
    _ ≤ _ := hc
    _ = _ := by ring

/-- A single scale suffices when the exponent is strictly supercritical.
The count and interaction constants are fixed before choosing the mesh,
time, density and flow. Both phase arguments may range independently over
the full balls of radius 1/m centred at the two selected sites. -/
theorem varSup_crossing_pairs {α : ℝ} (hα : 2 < α ∧ α < 3)
    (d : VarSupDirections) (B c F T : ℝ) (hB : 1 ≤ B)
    (hc : 0 < c) (hF : 0 < F) (hT : 0 < T) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ m₀ : ℕ,
    ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → ∀ C : Finset Phase,
    (∀ x ∈ C, x ∈ closedBall (0 : Phase) (2*10+4)) →
    (∀ p : Phase, ‖p‖ ≤ 10 → ∃ x ∈ C, dist p x ≤ 1/(m:ℝ)) →
    ∀ {t E S : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase},
    T/2 ≤ t → VarSupWindow d α t E S B c F f Φ →
    ∃ s : Finset (Phase × Phase), s ⊆ C ×ˢ C ∧ a*(m:ℝ)^10 ≤ s.card ∧
      ∀ p ∈ s, ∀ z ∈ closedBall p.1 (1/(m:ℝ)), ∀ z' ∈ closedBall p.2 (1/(m:ℝ)),
        b*(m:ℝ)^(α-1) ≤ J_kernel (pulledBackKernel α f Φ) t z z' := by
  classical
  have hB₀ := zero_lt_one.trans_le hB
  have hd := d.hδ
  have hL := zero_lt_one.trans_le d.hL
  let A := 4*B/d.δ
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (8*A/T)
  refine ⟨c^2*d.δ^9*T*A^2/(80*F^2), d.L*A^(1-α)/8192, by positivity, by positivity, m₀, ?_⟩
  intro m hmm hm C hC hcov t E S f Φ ht H
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₀ := hm₀.le.trans (Nat.cast_le.mpr hmm)
  have hr' : A/m ≤ t/4 := by
    rw [div_le_iff₀ hm']
    nlinarith only [(div_le_iff₀ hT).mp h₀,mul_le_mul_of_nonneg_right ht hm'.le]
  have hr : A/m ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith [H.ht.2]⟩
  have hε : 2 * B * (2/(m:ℝ)) ≤ d.δ * (A/m) := by
    unfold A
    apply le_of_eq
    field_simp
    ring
  obtain ⟨U,hcount,hU⟩ := varSup_crossing_many H hr hm hC hcov
  let s := varSupCountSet C U m
  refine ⟨s,Finset.filter_subset _ _,?_,?_⟩
  · exact encounter_count_scale (Q := c^2*d.δ^9) (by positivity)
      (pow_pos varSupW_pos 4) ht hF hm' hcount
  intro p hp z hz z' hz'
  obtain ⟨_,q,hq,h₁,h₂⟩ := Finset.mem_filter.mp hp
  obtain ⟨σ,hσ,hcross⟩ := hU q hq
  have hσ' : σ ∈ Icc 0 t := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hp₁ : dist z q.1 ≤ 2/(m:ℝ) := by
    rw [show (2:ℝ)/m = 1/m + 1/m by ring]
    linarith [dist_triangle z p.1 q.1,dist_comm p.1 q.1,mem_closedBall.mp hz]
  have hp₂ : dist z' q.2 ≤ 2/(m:ℝ) := by
    rw [show (2:ℝ)/m = 1/m + 1/m by ring]
    linarith [dist_triangle z' p.2 q.2,dist_comm p.2 q.2,mem_closedBall.mp hz']
  have hpert := varSup_crossing_perturb H hr hσ' hε hcross hp₁ hp₂
  refine le_trans (le_of_eq ?_) (varSup_crossing_signed hα H hr hr' hσ hpert)
  rw [Real.div_rpow hA.le hm'.le, show 1-α = -(α-1) by ring, Real.rpow_neg hm'.le, div_inv_eq_mul]
  ring

end RieszChaos.ProofsB
