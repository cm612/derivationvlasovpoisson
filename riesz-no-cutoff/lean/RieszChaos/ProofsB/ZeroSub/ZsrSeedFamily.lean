module

public import RieszChaos.ProofsB.ZeroSub.ZsrSeed
public import RieszChaos.ProofsB.ZeroSub.ZsbColumn

/-! # Uniform duration seed for the mixture kernels -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

set_option maxHeartbeats 700000 in
theorem zsr_seed_weighted {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (hrow : ∀ n t, t ∈ profileTimeInterval T → ∀ z, F n t (D.Φ t 0 z) = F n 0 z)
    (hcont : ∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n → ∀ a b,
      ContinuousOn (fun r => regularisedPulledBackKernel α χ R (F n) D.Φ r a b)
        (processTimeInterval T))
    {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      ∀ s ∈ processTimeInterval T, ∀ t ∈ processTimeInterval T, ∀ z y,
      |∫ r in s..t, regularisedPulledBackKernel α χ R (F n) D.Φ r z y +
        regularisedPulledBackKernel α χ R (F n) D.Φ r y z| ≤
          S * R ^ (1 - α) * (F n 0 z)^(-(2*l)) * (F n 0 y)^(-(2*l)) := by
  obtain ⟨E, hE, hfield⟩ := zsb_reg_field_le hα hχ H
  obtain ⟨M, hM, hdec⟩ := H.decay 0
  obtain ⟨B, hB, hBnd⟩ := H.score (2*l) (by positivity) (by linarith)
  obtain ⟨A, hA, hLip⟩ := H.score l hl (by linarith)
  obtain ⟨L₀, hL₀⟩ := FlatM4.pr_G_lipschitz hα hf
  let L : ℝ := max L₀ 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  let Cw := M ^ (2*l)
  let C := ((Nat.ceil (T * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) * max (12 * Real.sqrt L * T) 16
  let S := (2 * A * Cw) * (T + C + 2 * C / (1 - (2:ℝ) ^ (1-α))) + 2 * (B * Cw) * E * T
  have hα1 := hα.1
  have hden : 0 ≤ 1 - (2:ℝ) ^ (1-α) := sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith : 1-α < 0)).le
  have hS : 0 ≤ S := by dsimp [S, C, Cw]; have := hf.hT; positivity
  refine ⟨S, hS, fun R hR hR1 n hn s hs t ht z y => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hsub : processTimeInterval T ⊆ profileTimeInterval T :=
    fun _ hr => ⟨hr.1, hr.2.trans (by linarith)⟩
  let w := fun z => F n 0 z ^ (-(2*l))
  have hpos z : 0 < F n 0 z := (H.trans n hn).positive 0 h0 z
  have hw0 z : 0 ≤ w z := Real.rpow_nonneg (hpos z).le _
  have hwlow (z : Phase) : 1 ≤ Cw * w z := by
    have hb : F n 0 z ≤ M := by simpa only [pow_zero, one_mul] using hdec n hn 0 h0 z
    dsimp [Cw,w]
    rw [Real.rpow_neg (hpos z).le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (hpos z) _)]
    exact Real.rpow_le_rpow (hpos z).le hb (by positivity)
  have hle (a b : Phase) : w a ≤ Cw * w a * w b := by
    calc w a = w a * 1 := (mul_one _).symm
      _ ≤ w a * (Cw * w b) := mul_le_mul_of_nonneg_left (hwlow b) (hw0 a)
      _ = _ := by ring
  have hforce (r : ℝ) (hr : r ∈ processTimeInterval T) (x y : Pos) :
      ‖rieszField α f r x - rieszField α f r y‖ ≤ L * ‖x - y‖ := by
    have h := (hL₀ r).dist_le_mul x y
    simp only [dist_eq_norm, FlatM4.pr_G, flowClamp_eq_of_mem (hsub hr)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsco (r : ℝ) (hr : r ∈ processTimeInterval T) (a b : Phase) :
      ‖velocityScore (F n) r (D.Φ r 0 a)‖ ≤ (B*Cw) * w a * w b := by
    have h := (hBnd n hn r (hsub hr)).1 (D.Φ r 0 a)
    have he : F n r (D.Φ r 0 a) = F n 0 a :=
      hrow n r (hsub hr) a
    change ‖velocityScore (F n) r (D.Φ r 0 a)‖ ≤ B * (F n r (D.Φ r 0 a)) ^ (-(2*l)) at h
    rw [he] at h
    change ‖velocityScore (F n) r (D.Φ r 0 a)‖ ≤ B * w a at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hle a b) hB).trans_eq (by ring))
  have hdel (r : ℝ) (hr : r ∈ processTimeInterval T) (a b : Phase) :
      ‖velocityScore (F n) r (D.Φ r 0 a) - velocityScore (F n) r (D.Φ r 0 b)‖ ≤
        (2*A*Cw) * ‖D.Φ r 0 a - D.Φ r 0 b‖ * w a * w b := by
    have h := (hLip n hn r (hsub hr)).2 (D.Φ r 0 a) (D.Φ r 0 b)
    have hea : F n r (D.Φ r 0 a) = F n 0 a :=
      hrow n r (hsub hr) a
    have heb : F n r (D.Φ r 0 b) = F n 0 b :=
      hrow n r (hsub hr) b
    change ‖velocityScore (F n) r (D.Φ r 0 a) - velocityScore (F n) r (D.Φ r 0 b)‖ ≤
      A * ‖D.Φ r 0 a - D.Φ r 0 b‖ * ((F n r (D.Φ r 0 a)) ^ (-(2*l)) +
        (F n r (D.Φ r 0 b)) ^ (-(2*l))) at h
    rw [hea, heb] at h
    change ‖velocityScore (F n) r (D.Φ r 0 a) - velocityScore (F n) r (D.Φ r 0 b)‖ ≤
      A * ‖D.Φ r 0 a - D.Φ r 0 b‖ * (w a + w b) at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hle a b) (hle b a))
      (mul_nonneg hA (norm_nonneg _))).trans_eq ?_)
    ring
  exact zsr_seed (g := F n) (w := w) (A := 2 * A * Cw) (B := B * Cw) D.frame hα hχ
    hf.hT hL (by positivity) (by positivity) hE hR hR1
    hforce hw0 hsco hdel (fun r hr x => hfield R hR n hn r (hsub hr) x)
    (hcont R hR n hn) hs ht z y

#print axioms zsr_seed_weighted

end RieszChaos.ProofsB
