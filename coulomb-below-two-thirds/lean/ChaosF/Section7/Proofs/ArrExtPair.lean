module

public import ChaosF.Section7.Proofs.ArrExtDefs
public import ChaosF.Section7.Proofs.ArrExtScales
public import ChaosF.Section6.Proofs.PairCapOccupation
public import ChaosF.Section4.Proofs.RatioVelocity
public import ChaosF.Section4.Proofs.MissContinuous

/-! # One-source exterior impulse bounds -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

private theorem arr_ext_pair_fast {a b d : ℝ} {X V : ℝ → Pos}
    (hab : a ≤ b) (hd : 0 < d) (v : Pos) (hv : 0 < ‖v‖)
    (hX : ∀ u ∈ Icc a b, HasDerivAt X (V u) u)
    (hc : ContinuousOn V (Icc a b))
    (hclose : ∀ u ∈ Icc a b, ‖V u-v‖ ≤ ‖v‖/4)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (k : ℝ) (hk : 0 ≤ k)
    (hbound : ∀ u ∈ Icc a b, f u ≤ k/(d+‖X u‖)^2) :
    (∫ u in a..b, f u) ≤ 4*k/(d*‖v‖) := by
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']
  have hev : inner ℝ e v = ‖v‖ := by
    unfold e
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hv.ne']
  let g (u : ℝ) := inner ℝ e (X u)
  let g' (u : ℝ) := inner ℝ e (V u)
  have hg (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt g (g' u) u := by
    simpa only [g,g',inner_zero_left,add_zero] using
      (hasDerivAt_const u e).inner ℝ (hX u hu)
  have hg' : ContinuousOn g' (Icc a b) := continuousOn_const.inner hc
  have hm (u : ℝ) (hu : u ∈ Icc a b) : ‖v‖/2 ≤ g' u := by
    have h := abs_real_inner_le_norm e (V u-v)
    rw [he,one_mul,inner_sub_right,hev] at h
    have hlow := (abs_le.mp (h.trans (hclose u hu))).1
    dsimp [g']
    linarith
  let G (u : ℝ) := (1 + |g u| / d) ^ (-(2:ℝ))
  have hG : ContinuousOn G (Icc a b) := by
    have hgc : ContinuousOn g (Icc a b) := fun u hu => (hg u hu).continuousAt.continuousWithinAt
    have hb : ContinuousOn (fun u => (1:ℝ) + |g u| / d) (Icc a b) :=
      continuousOn_const.add (hgc.abs.div_const d)
    exact hb.rpow_const (fun u _ => Or.inl (ne_of_gt (by positivity :
      0 < 1 + |g u| / d)))
  calc
    _ ≤ ∫ u in a..b, (k/d^2) * G u := by
      apply intervalIntegral.integral_mono_on hab
        (hf.intervalIntegrable_of_Icc hab) ((continuousOn_const.mul hG).intervalIntegrable_of_Icc hab)
      intro u hu
      have hge : |g u| ≤ ‖X u‖ := by simpa only [g,he,one_mul] using abs_real_inner_le_norm e (X u)
      refine (hbound u hu).trans ?_
      have hp : 0 < 1 + |g u| / d := by positivity
      dsimp [G]
      rw [Real.rpow_neg hp.le, Real.rpow_two]
      calc
        _ ≤ k/(d+|g u|)^2 :=
          div_le_div_of_nonneg_left hk (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        _ = _ := by
          rw [show 1 + |g u| / d = (d + |g u|) / d by field_simp [hd.ne'],
            div_pow]
          field_simp [hd.ne', (show 0 < d + |g u| by positivity).ne']
    _ = (k/d^2) * ∫ u in Icc a b, G u := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
    _ ≤ (k/d^2) * (2*d/(‖v‖/2)) :=
      mul_le_mul_of_nonneg_left (pi_projection_occupation d (‖v‖/2) a b hd
        (by positivity) hab g g' hg hg' hm) (by positivity)
    _ = _ := by field_simp <;> ring

private theorem arr_ext_pair_envelope {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (x : Pos) :
    ‖outForce χ ζ ε d x‖ ≤ 64/(d+‖x‖)^2 := by
  by_cases hn : ‖x‖ ≤ d/4
  · rw [xt_out_zero hχ hd hn,norm_zero]
    positivity
  · have hp : 0 < ‖x‖ := by linarith
    refine (xt_out_le hχ hζ hε hd x).1.trans ?_
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle := pow_le_pow_left₀ (by positivity : 0 ≤ d + ‖x‖)
      (show d+‖x‖ ≤ 8*‖x‖ by linarith) 2
    nlinarith only [hle]

theorem arr_ext_pair (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ x z : Phase, (∫ u in L.I.a..L.I.b, ‖arr_ext_g F.E L.I b χ x u z‖) ≤
        C*L.sq*((scTau N^3+‖x.2-z.2‖)⁻¹) := by
  obtain ⟨n,hn⟩ := cap_small_power (219583*eta) (1/(16*max 1 Cf))
    (by norm_num [eta]) (by positivity)
  refine ⟨512,by norm_num,n,?_⟩
  intro F N L b hN h ho x z
  obtain ⟨A,hok⟩ := ho
  obtain ⟨hqh,hh₁,hh, hqd,_,hτd,hsq,hqeq⟩ := arr_ext_scales L h.two ⟨A,hok⟩
  let I := L.I
  let s := I.from' b
  let d := dPlus I.h N
  let q := charge N
  let τ := scTau N
  let w := ‖x.2-z.2‖
  let X (u : ℝ) := (F.E.φ u s x).1 - (F.E.φ u s z).1
  let V (u : ℝ) := (F.E.φ u s x).2 - (F.E.φ u s z).2
  let B (u : ℝ) := ChaosF.E F.E.f u (F.E.φ u s x).1 - ChaosF.E F.E.f u (F.E.φ u s z).1
  let f (u : ℝ) := ‖arr_ext_g F.E I b χ x u z‖
  have ht : I.InTime F.E.T := ⟨h.ok.start.trans hok.start,hok.order,
    hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  have hpad := miss_padded h.env ht
  have hs := miss_from_mem ht b
  have hnp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hq : 0 < q := inv_pos.mpr hnp
  have hd : 0 < d := hq.trans_le hqd
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hnp _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hnp _
  have hCf := h.env.data.C_pos.le
  have hX (u : ℝ) (hu : u ∈ Icc I.a I.b) : HasDerivAt X (V u) u :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hpad hs) u (hpad hu) x)).sub
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hpad hs) u (hpad hu) z))
  have hV (u : ℝ) (hu : u ∈ Icc I.a I.b) : HasDerivAt V (B u) u :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hpad hs) u (hpad hu) x)).sub
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hpad hs) u (hpad hu) z))
  have hVinit : V s = x.2-z.2 := by
    dsimp only [V]
    rw [h.env.flow.self s (hpad hs),h.env.flow.self s (hpad hs)]
  have hf : ContinuousOn f (Icc I.a I.b) := by
    have hx : ContinuousOn X (Icc I.a I.b) := fun u hu => (hX u hu).continuousAt.continuousWithinAt
    have hg : ContinuousOn (fun u => outForce χ F.E.ζ (F.E.ε N) d (X u)) (Icc I.a I.b) :=
      (miss_out_cont χ F.E.ζ hχ h.env.cut _ _ hε hd).comp_continuousOn hx
    change ContinuousOn (fun u => ‖q • outForce χ F.E.ζ (F.E.ε N) d (X u)‖) (Icc I.a I.b)
    exact (hg.const_smul q).norm
  have hbound (u : ℝ) (hu : u ∈ Icc I.a I.b) : f u ≤ (64*q)/(d+‖X u‖)^2 := by
    change ‖q • outForce χ F.E.ζ (F.E.ε N) d (X u)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hq.le, mul_comm 64 q, mul_div_assoc q]
    exact mul_le_mul_of_nonneg_left (arr_ext_pair_envelope hχ h.env.cut hε hd _) hq.le
  have hconst {r : ℝ} (hr : 0 < r) (hrX : ∀ u ∈ Icc I.a I.b, r ≤ d+‖X u‖) :
      (∫ u in I.a..I.b, f u) ≤ 64*q*I.h/r^2 := by
    calc
      _ ≤ ∫ u in I.a..I.b, (64*q)/r^2 := by
        apply intervalIntegral.integral_mono_on ht.order (hf.intervalIntegrable_of_Icc ht.order)
          intervalIntegrable_const
        intro u hu
        exact (hbound u hu).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hr.le (hrX u hu) 2))
      _ = (I.b-I.a)*(64*q/r^2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ I.h*(64*q/r^2) := mul_le_mul_of_nonneg_right ht.length (by positivity)
      _ = _ := by ring
  have hsq₀ : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hsw : 0 < τ^3+w := by dsimp [w]; positivity
  change (∫ u in I.a..I.b, f u) ≤ 512*L.sq*(τ^3+w)⁻¹
  by_cases hw : w ≤ τ^3
  · calc
      _ ≤ 64*q*I.h/d^2 := hconst hd (fun _ _ => le_add_of_nonneg_right (norm_nonneg _))
      _ = 64*L.sq*(I.h/d) := by change q = L.sq*d at hqeq; rw [hqeq]; field_simp
      _ ≤ 64*L.sq*(1/τ^3) := by
        apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 64*L.sq by positivity)
        apply (div_le_div_iff₀ hd (pow_pos hτ 3)).mpr
        change I.h*τ^3 ≤ 1*d
        simpa only [one_mul,mul_comm I.h] using hτd
      _ ≤ _ := by
        rw [← div_eq_mul_inv, mul_one_div, div_le_div_iff₀ (by positivity) hsw]
        exact (mul_le_mul_of_nonneg_left (show τ^3+w ≤ 8*τ^3 by linarith) (by positivity :
          0 ≤ 64*L.sq)).trans_eq (by ring)
  have hw₀ : 0 < w := (pow_pos hτ 3).trans (lt_of_not_ge hw)
  have hfast : (∫ u in I.a..I.b, f u) ≤ 256*L.sq/w := by
    by_cases hx : ∃ u ∈ Icc I.a I.b, ‖X u‖ ≤ w
    · obtain ⟨u,hu,hxu⟩ := hx
      have hsmall : sch1 N ≤ 1/(16*max 1 Cf) := by
        simpa only [sch1,powScale,Int.cast_neg,Int.cast_ofNat,neg_mul] using hn N hN
      have hlen : Cf*(I.b-I.a) ≤ 1/16 := by
        have hle := ht.length.trans (hh₁.trans hsmall)
        have hp : 0 < 16*max 1 Cf := by positivity
        have hm := (le_div_iff₀ hp).mp hle
        have hcoef := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Cf)
          (sub_nonneg.mpr ht.order)
        linarith only [hm,hcoef]
      have hlen₂ : Cf*(I.b-I.a)^2 ≤ 1/16 := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sub_nonneg.mpr ht.order)
          (ht.length.trans hh)) hCf).trans hlen
      have hB (v : ℝ) (hv : v ∈ Icc I.a I.b) : ‖B v‖ ≤ Cf*‖X v‖ :=
        sp_E_lip F.E.T pad Cf cf F.E.f h.env.data v (hpad hv) _ _
      have hclose := ratio_velocity_stability Cf w w hs hu hCf hlen hlen₂
        hw₀.le hw₀ le_rfl hX hV hB hxu (by rw [hVinit])
      have hocc := arr_ext_pair_fast ht.order hd (x.2-z.2) hw₀ hX
        (fun v hv => (hV v hv).continuousAt.continuousWithinAt)
        (fun v hv => calc
          ‖V v - (x.2-z.2)‖ = ‖V v - V s‖ := by rw [hVinit]
          _ ≤ w/4 := hclose v hv) f hf (64*q) (by positivity) hbound
      refine hocc.trans_eq ?_
      change q = L.sq*d at hqeq
      rw [hqeq]
      change 4*(64*(L.sq*d))/(d*w) = _
      field_simp <;> ring
    · have hsqτ : L.sq ≤ τ^3 := by
        calc
          _ ≤ Real.sqrt q := Real.sqrt_le_sqrt (mul_le_of_le_one_right hq.le hh)
          _ = (N:ℝ)^(-(1/2:ℝ)) := by
            unfold q charge
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hnp.le]
            norm_num
          _ ≤ _ := by
            dsimp [τ]
            unfold scTau powScale
            rw [← Real.rpow_mul_natCast hnp.le]
            exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
      have hhw : I.h*d ≤ w := by
        change I.h*d = L.sq at hsq
        rw [hsq]
        exact hsqτ.trans (le_of_lt (lt_of_not_ge hw))
      have hk := hconst hw₀ (fun u hu => by
        have hlt := lt_of_not_ge (fun h => hx ⟨u,hu,h⟩)
        linarith)
      refine hk.trans ?_
      change q = L.sq*d at hqeq
      rw [hqeq, div_le_div_iff₀ (by positivity) hw₀]
      have hm := mul_le_mul_of_nonneg_left hhw (show 0 ≤ 64*L.sq*w by positivity)
      have hp : 0 ≤ L.sq*w^2 := by positivity
      nlinarith only [hm,hp]
  refine hfast.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hw₀ hsw]
  exact (mul_le_mul_of_nonneg_left (show τ^3+w ≤ 2*w by linarith [lt_of_not_ge hw])
    (show 0 ≤ 256*L.sq by positivity)).trans_eq (by ring)

end ChaosF.Proofs
