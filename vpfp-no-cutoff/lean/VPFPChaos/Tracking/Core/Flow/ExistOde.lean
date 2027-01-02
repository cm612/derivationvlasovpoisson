module

public import VPFPChaos.Tracking.Core.Flow.Ode
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global existence of integral solutions for Lipschitz ODEs

A continuous field on `[0,T] × V` which is Lipschitz in the phase with constant `L` and bounded at
the origin by `B` admits an integral solution through every point on every interval `[a,b] ⊆ [0,T]`.
The proof uses the Picard-Lindelöf theorem on intervals of length `1/(2(L+1))` and gluing.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open MeasureTheory Set Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Local existence on an interval of length at most `1/(2(L+1))`. -/
theorem trkCF_local_exists {G : ℝ → V → V} {T L B : ℝ}
    (hc : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hlip : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V, ‖G r y - G r y'‖ ≤ L * ‖y - y'‖)
    (hB : ∀ r ∈ Icc (0 : ℝ) T, ‖G r 0‖ ≤ B) (hL : 0 ≤ L) (hB0 : 0 ≤ B)
    {c d : ℝ} (hsub : Icc c d ⊆ Icc 0 T) (hcd : c ≤ d)
    (hδ : d - c ≤ 1 / (2 * (L + 1))) (x : V) :
    ∃ α : ℝ → V, trkCF_IsSol G c d α ∧ α c = x := by
  set R : ℝ := 2 * (B + L * ‖x‖ + 1) * (d - c) with hR
  set C : ℝ := B + L * (‖x‖ + R) with hC
  have hR0 : 0 ≤ R := by
    rw [hR]; have : 0 ≤ d - c := by linarith
    positivity
  have hC0 : 0 ≤ C := by
    rw [hC]; have := norm_nonneg x; positivity
  have hLd : L * (d - c) ≤ 1 / 2 := by
    have h1 : 0 ≤ L := hL
    have h2 : (d - c) * (2 * (L + 1)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (L + 1))).1 hδ
      linarith
    nlinarith
  have hCR : C * (d - c) ≤ R := by
    have hd0 : 0 ≤ d - c := by linarith
    have hn := norm_nonneg x
    have hA : (B + L * ‖x‖) * (d - c) ≤ (B + L * ‖x‖ + 1) * (d - c) := by
      nlinarith
    have hBR : R = 2 * (B + L * ‖x‖ + 1) * (d - c) := hR
    have hLR : L * R * (d - c) ≤ R / 2 := by
      have : L * (d - c) ≤ 1 / 2 := hLd
      have h3 : L * R * (d - c) = R * (L * (d - c)) := by ring
      rw [h3]; nlinarith
    have : C * (d - c) = (B + L * ‖x‖) * (d - c) + L * R * (d - c) := by
      rw [hC]; ring
    rw [this]
    have : (B + L * ‖x‖) * (d - c) ≤ R / 2 := by
      rw [hBR]; nlinarith
    linarith
  -- Picard-Lindelöf data
  have hmem : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have P : IsPicardLindelof G (⟨c, hmem⟩ : Icc c d) x (Real.toNNReal R) 0 (Real.toNNReal C)
      (Real.toNNReal L) := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]
      exact hlip t (hsub ht) y y'
    · intro y _
      have hcont : Continuous (fun t : ℝ => (t, y)) := continuous_id.prodMk continuous_const
      exact hc.comp hcont.continuousOn (fun t ht => ⟨hsub ht, mem_univ _⟩)
    · intro t ht y hy
      have hyn : ‖y‖ ≤ ‖x‖ + R := by
        have h1 : dist y x ≤ (Real.toNNReal R : ℝ) := mem_closedBall.1 hy
        rw [dist_eq_norm, Real.coe_toNNReal _ hR0] at h1
        have h2 := norm_add_le (y - x) x
        rw [sub_add_cancel] at h2
        linarith
      have h1 : ‖G t y‖ ≤ B + L * ‖y‖ := by
        have h4 : ‖G t y - G t 0‖ ≤ L * ‖y - 0‖ := hlip t (hsub ht) y 0
        rw [sub_zero] at h4
        have h3 := norm_le_insert' (G t y) (G t 0)
        linarith [hB t (hsub ht)]
      have h5 : L * ‖y‖ ≤ L * (‖x‖ + R) := mul_le_mul_of_nonneg_left hyn hL
      rw [Real.coe_toNNReal _ hC0]
      linarith
    · have h0 : max (d - c) (c - c) = d - c := by
        rw [sub_self]; exact max_eq_left (by linarith)
      show ((Real.toNNReal C : ℝ)) * max (d - c) (c - c) ≤ (Real.toNNReal R : ℝ) - ((0 : NNReal) : ℝ)
      rw [Real.coe_toNNReal _ hC0, Real.coe_toNNReal _ hR0, NNReal.coe_zero, sub_zero, h0]
      exact hCR
  obtain ⟨α, hα⟩ := P.exists_forall_mem_closedBall_eq_forall_mem_Icc_hasDerivWithinAt
  have hx := hα x (Metric.mem_closedBall_self le_rfl)
  refine ⟨α x, ⟨fun t ht => (hx.2 t ht).continuousWithinAt, ?_⟩, hx.1⟩
  intro u hu
  have hsub' : Icc c u ⊆ Icc 0 T := fun r hr => hsub ⟨hr.1, hr.2.trans hu.2⟩
  have hcont : ContinuousOn (α x) (Icc c u) := fun t ht =>
    (hx.2 t ⟨ht.1, ht.2.trans hu.2⟩).continuousWithinAt.mono (Icc_subset_Icc le_rfl hu.2)
  have hint : IntervalIntegrable (fun r => G r (α x r)) volume c u :=
    (trkCF_integrand_continuousOn hc hsub' hcont).intervalIntegrable_of_Icc hu.1
  have hftc : ∫ r in c..u, G r (α x r) = α x u - α x c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont ?_ hint
    intro r hr
    exact (hx.2 r ⟨hr.1.le, hr.2.le.trans hu.2⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hu.2))
  rw [hftc]
  abel

/-- Global existence of an integral solution on `[a,b] ⊆ [0,T]` through any point at time `a`. -/
theorem trkCF_exists {G : ℝ → V → V} {T L B : ℝ}
    (hc : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hlip : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V, ‖G r y - G r y'‖ ≤ L * ‖y - y'‖)
    (hB : ∀ r ∈ Icc (0 : ℝ) T, ‖G r 0‖ ≤ B) (hL : 0 ≤ L) (hB0 : 0 ≤ B)
    {a b : ℝ} (hsub : Icc a b ⊆ Icc 0 T) (hab : a ≤ b) (x : V) :
    ∃ γ : ℝ → V, trkCF_IsSol G a b γ ∧ γ a = x := by
  set δ : ℝ := 1 / (2 * (L + 1)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have key : ∀ k : ℕ, ∀ d : ℝ, a ≤ d → d ≤ b → d ≤ a + k * δ →
      ∃ γ : ℝ → V, trkCF_IsSol G a d γ ∧ γ a = x := by
    intro k
    induction k with
    | zero =>
      intro d had hdb hd
      have hda : d = a := by
        simp only [Nat.cast_zero, zero_mul, add_zero] at hd
        linarith
      refine ⟨fun _ => x, ⟨continuousOn_const, fun u hu => ?_⟩, rfl⟩
      have hua : u = a := by
        have h1 := hu.1
        have h2 := hu.2
        linarith
      rw [hua]
      simp
    | succ k ih =>
      intro d had hdb hd
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
      set c := min d (a + k * δ) with hcdef
      have hca : a ≤ c := le_min had (by linarith)
      have hcd : c ≤ d := min_le_left _ _
      have hck : c ≤ a + k * δ := min_le_right _ _
      obtain ⟨γ₁, h₁, h₁a⟩ := ih c hca (hcd.trans hdb) hck
      have hsubcd : Icc c d ⊆ Icc 0 T := fun r hr => hsub ⟨hca.trans hr.1, hr.2.trans hdb⟩
      have hd' : d ≤ a + (k + 1) * δ := by
        push_cast at hd
        linarith
      have hdc : d - c ≤ 1 / (2 * (L + 1)) := by
        rcases le_total d (a + k * δ) with h | h
        · have : c = d := min_eq_left h
          rw [this, sub_self]
          positivity
        · have : c = a + k * δ := min_eq_right h
          rw [this, hδdef] at *
          nlinarith
      obtain ⟨α, hα, hαc⟩ := trkCF_local_exists hc hlip hB hL hB0 hsubcd hcd hdc (γ₁ c)
      have hsub' : Icc a d ⊆ Icc 0 T := fun r hr => hsub ⟨hr.1, hr.2.trans hdb⟩
      obtain ⟨γ, hγ, hγA⟩ := trkCF_glue hc hsub' hca hcd h₁ hα hαc
      exact ⟨γ, hγ, by rw [hγA a ⟨le_rfl, hca⟩, h₁a]⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
  have hbk : b ≤ a + k * δ := by
    have h1 : b - a < k * δ := by
      have := (div_lt_iff₀ hδpos).1 hk
      linarith
    linarith
  exact key k b hab le_rfl hbk

end VPFPChaos.Tracking.Core.Flow
