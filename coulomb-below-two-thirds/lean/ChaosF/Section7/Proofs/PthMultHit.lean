module

public import ChaosF.Section7.Proofs.PthOmitTransport
public import ChaosF.Section7.Proofs.PthLargeFlow
public import ChaosF.Section7.Proofs.PthWorkFlow
public import ChaosF.Section6.Proofs.PairCapFast

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

private theorem pth_mult_hit_swap {V : Type*} [SeminormedAddCommGroup V] (x : Bool → V)
    (d : ℝ) (h : ‖x true - x false‖ ≤ d) (a b : Bool) : ‖x b - x a‖ ≤ d := by
  have hd := (norm_nonneg _).trans h
  cases b <;> cases a
  · simpa only [sub_self, norm_zero] using hd
  · rwa [norm_sub_rev]
  · exact h
  · simpa only [sub_self, norm_zero] using hd

/-- Reissue the source mark at the tested launch and retain a hit at the change-test time. -/
theorem pth_mult_hit {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ₀)
    (hz : F.E.Solution Z) (e : ℝ) (_he : 0 ≤ e)
    (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1 / 8) (r u : ℝ) (hr : 0 < r)
    (hrg : 256 * scTau N * scRf N * GG N ≤ r ^ 2)
    (hug : 128 * GG N + 2 * |Cf| * scTau N ≤ u)
    (i k : Fin N) (hi : scTau N * dvv F L Z i ≤ e * scRf N)
    (a b : Bool) (hc : Chg F L a (Z (L.I.from' a)) 64 i k) :
    Hits F L b (Z (L.I.from' b)) (pth_omit_launch F L Z b a k) r u F.α F.θ i := by
  obtain ⟨t, ht, hc⟩ := hc
  let R := scRf N
  let τ := scTau N
  let A := Real.exp (max 1 Cf)
  let δ := dvv F L Z i
  let x (w : Bool) := F.path (L.I.from' w) (Z (L.I.from' w)) i t
  let z := F.path (L.I.from' a) (Z (L.I.from' a)) k t
  let y := max R ‖(x a).1 - z.1‖
  let v := max (y / τ) (spd F L a (Z (L.I.from' a)) i k)
  change y * v ≤ 64 * R * GG N ∧ v ≤ 64 * GG N at hc
  have hab : F.Setup L.I.a P Bs T pad Cf cf N := hF false
  have hτ : 0 < τ := powScale_pos _ (by omega)
  have hR : 0 < R := powScale_pos _ (by omega)
  have hy : 0 ≤ y := hR.le.trans (le_max_left _ _)
  have hδ : 0 ≤ δ := Real.sSup_nonneg (fun _ ⟨_, _, h'⟩ => h' ▸ norm_nonneg _)
  have hA : 0 < A := Real.exp_pos _
  have hgain : (1 + A) * (τ * δ) ≤ R / 8 := by
    calc
      _ ≤ (1 + A) * (e * R) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = ((1 + A) * e) * R := by ring
      _ ≤ (1 / 8 : ℝ) * R := mul_le_mul_of_nonneg_right hs hR.le
      _ = _ := by ring
  have hyv : y / τ ≤ v := le_max_left _ _
  have hRy : R ≤ y := le_max_left _ _
  have hRu : R / τ ≤ 64 * GG N := (div_le_div_of_nonneg_right hRy hτ.le).trans (hyv.trans hc.2)
  have hyr : 2 * y ≤ r := by
    have hterm : y * (y / τ) ≤ 64 * R * GG N :=
      (mul_le_mul_of_nonneg_left hyv hy).trans hc.1
    have hsq : y ^ 2 ≤ 64 * R * GG N * τ := by
      apply (div_le_iff₀ hτ).mp
      rw [pow_two, mul_div_assoc]
      exact hterm
    have hsq' : (2 * y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hrg]
    exact le_of_not_gt fun hlt => (not_lt_of_ge hsq') (pow_lt_pow_left₀ hlt hr.le (by decide))
  have hpos : ‖(x b).1 - (x a).1‖ ≤ R / 8 :=
    (pth_mult_hit_swap (fun w => (x w).1) _ (pth_large_flow_one F L Z P Bs T pad Cf cf Λ₀
      hN hab ho hz i t ht) a b).trans hgain
  have hphase : ‖x b - x a‖ ≤ A * δ :=
    pth_mult_hit_swap x _ (pth_work_flow F L Z P Bs T pad Cf cf Λ₀ hN hab ho hz i t ht) a b
  have hvel : ‖(x b).2 - (x a).2‖ ≤ R / τ := by
    refine ((norm_snd_le (x b - x a)).trans hphase).trans ?_
    apply (le_div_iff₀ hτ).mpr
    nlinarith only [hgain, hR.le, mul_nonneg hτ.le hδ]
  have ha : ‖(x a).2 - z.2‖ ≤ v + 2 * |Cf| * τ := by
    have hd := cap_rel_vel_bound (L.I.from' a) (Z (L.I.from' a)) P Bs T pad Cf cf (hF a) i k t ht
    let w := (F.rel (L.I.from' a) (Z (L.I.from' a)) i k F.α).2
    have htri : ‖(x a).2 - z.2‖ ≤ ‖((x a).2 - z.2) - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (((x a).2 - z.2) - w) w
    have hw : ‖w‖ ≤ v := le_max_right _ _
    exact htri.trans ((add_le_add hd hw).trans (by
      have hC := mul_le_mul_of_nonneg_right (le_abs_self Cf) hτ.le
      linarith))
  have hcomp := (pth_omit_transport F L Z P Bs T pad Cf cf Λ₀ hN hF ho b a k).1 t ht
  refine ⟨t, ht, ?_⟩
  rw [hcomp]
  change ‖(x b).1 - z.1‖ ≤ r ∧ ‖(x b).2 - z.2‖ ≤ u
  constructor
  · have htri : ‖(x b).1 - z.1‖ ≤ ‖(x b).1 - (x a).1‖ + ‖(x a).1 - z.1‖ := by
      simpa only [dist_eq_norm] using dist_triangle (x b).1 (x a).1 z.1
    exact htri.trans (by linarith [le_max_right R ‖(x a).1 - z.1‖])
  · have htri : ‖(x b).2 - z.2‖ ≤ ‖(x b).2 - (x a).2‖ + ‖(x a).2 - z.2‖ := by
      simpa only [dist_eq_norm] using dist_triangle (x b).2 (x a).2 z.2
    exact htri.trans (by linarith [hc.2])

end ChaosF.Proofs
