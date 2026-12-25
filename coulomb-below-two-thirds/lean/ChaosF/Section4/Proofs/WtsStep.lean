module

public import ChaosF.Section4.Proofs.WtsRow
public import ChaosF.Section4.Proofs.WtsNum
public import ChaosF.Section2.Proofs.ImpDet
public import ChaosF.Section4.Proofs.RatioSupport

/-! `work_to_signed`: the estimate on one inner step, all data given. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos ChaosF.S4
open scoped ENNReal

variable {N : ℕ}

/-- The deterministic estimate on one inner step, with all constants bounded by `Q`. -/
theorem wts_step {pad Cf cf : ℝ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (E : Env) (hE : E.Good pad Cf cf) (N : ℕ) (hN2 : 2 ≤ N)
    (I : Step N) (hI : I.InTime E.T) (hIn : I.Inner) (Z : ℝ → Config N) (hZ : E.Solution Z) (back : Bool) (S₀ S : Finset (Fin N))
    (hS : S ⊆ S₀) {Q C₄ : ℝ} (hQ : 1 ≤ Q) (hC₄ : 0 ≤ C₄) {Λ : ℝ} (hΛ : Λ ≤ Q) (hLQ : logScale N ≤ Q)
    (hprices : I.Prices E back Λ S₀ (Z (I.from' back)))
    (s : Fin N → ℝ) (hs : ∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) (hss : ∑ i ∈ S₀, s i ^ 2 ≤ Λ * scH N)
    (hfar : ∑ i ∈ S₀, (∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j)) ^ 2 ≤ Q * N)
    (hrow : ∀ i, (∫ u in I.a..I.b, ‖wts_row E χ (wts_y N) (I.from' back) u (Z (I.from' back)) i‖) ≤ C₄ * (I.h * wts_y N))
    (hMom : ((Sᶜ).card : ℝ) ≤ Q ^ 2 * pPlus (scH N) N)
    {Fd : ℝ} (hFd : ∑ i ∈ S, ∑ j ∈ S.erase i, I.fdiff E Z (nearK E χ N) back i j ≤ Fd) (hFd0 : 0 ≤ Fd)
    (hε : 0 < E.ε N) (hεd : E.ε N ≤ dPlus I.h N) (hdh : dPlus I.h N ≤ I.h) (hy1 : wts_y N ≤ 1) (hτ1 : scTau N ≤ 1)
    (hτh : scTau N * scH N ≤ scD N)
    (hdw : ∀ i ∈ S₀, ∀ j ∈ S₀, (∫ u in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) ^ 2) ≤
      16 * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)) :
    |(I.work E (nearK E χ N) S Z - I.work E (nearK E χ N) S (I.ref E Z back)) - I.signedWork E Z (nearK E χ N) back S| ≤
      Cf * (Q * Real.sqrt (scH N) * Fd + Q ^ 3 * (64 + 4 + (48 * Real.pi * wts_M Cf cf + C₄ + 2) + 108 * wts_M Cf cf * ballVol) *
        scH N * (1 + wts_y N * Real.sqrt (N * scH N))) := by
  have hN : 1 ≤ N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  set h := scH N with hH
  have hIh : I.h = h := hIn.1
  have h0 : 0 < h := by rw [hH]; unfold scH powScale; positivity
  have h1 : h ≤ 1 := by
    rw [hH]
    unfold scH powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  set y := wts_y N with hyd
  obtain ⟨hy0, hy3, _, hDy, _, _⟩ := wts_y_facts hN
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hk := wts_kern E hE χ hχ N hε hN hy0
  have hq0 : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
  set q := charge N with hqd
  have hqN : q * N ≤ 1 := by
    change (N:ℝ)⁻¹ * N ≤ 1
    rw [inv_mul_cancel₀ hn.ne']
  set z := Z (I.from' back) with hz
  have hQ0 : 0 ≤ Q := by linarith
  have hQQ2 : Q ≤ Q ^ 2 := by nlinarith only [hQ]
  have hQ21 : 1 ≤ Q ^ 2 := hQ.trans hQQ2
  have hQ3 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ (by norm_num)
  have hQQ3 : Q ≤ Q ^ 3 := hQQ2.trans hQ3
  -- the deviations on the whole source list
  have hsnn : ∀ i ∈ S₀, 0 ≤ s i := fun i hi => (norm_nonneg _).trans (hs i hi I.a (left_mem_Icc.mpr hI.order))
  have hsS : ∑ i ∈ S, s i ^ 2 ≤ Q * h :=
    (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans (hss.trans (mul_le_mul_of_nonneg_right hΛ h0.le))
  set sm := Q * Real.sqrt h with hsm
  have hsm0 : 0 ≤ sm := by positivity
  have hQh : Real.sqrt (Q * h) ≤ sm := by
    rw [Real.sqrt_mul hQ0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hQ0]
    exact hQQ2
  have hsmax : ∀ i ∈ S, s i ≤ sm := by
    intro i hi
    refine le_trans ?_ hQh
    refine Real.le_sqrt_of_sq_le ?_
    exact (single_le_sum (f := fun i => s i ^ 2) (fun _ _ => sq_nonneg _) hi).trans hsS
  set Ssum := ∑ i ∈ S, s i with hSsd
  have hSs0 : 0 ≤ Ssum := sum_nonneg fun i hi => hsnn i (hS hi)
  have hSsum : Ssum ≤ Q * Real.sqrt (N * h) := by
    have h2 : Ssum ^ 2 ≤ Q * ((N:ℝ) * h) := by
      have h3 := sq_sum_le_card_mul_sum_sq (s := S) (f := s)
      refine h3.trans ?_
      have h4 : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin N)
      exact (mul_le_mul h4 hsS (sum_nonneg fun _ _ => sq_nonneg _) hn.le).trans_eq (by ring)
    have h5 : Ssum ≤ Real.sqrt (Q * ((N:ℝ) * h)) := Real.le_sqrt_of_sq_le h2
    rw [Real.sqrt_mul hQ0] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [Real.sqrt_le_left hQ0]
    exact hQQ2
  -- the near pairs
  set nr := fun i => (S₀.erase i).filter (fun j => I.near E back (z i) (z j)) with hnr
  set β := fun i => ∑ j ∈ nr i, I.pb E back (z i) (z j) with hβ
  set γ := fun i => ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (z i) (z j) with hγ
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  have hpr (i j : Fin N) : E.ε N ≤ I.pr E back (z i) (z j) := by
    unfold Step.pr
    refine le_csInf ((Set.nonempty_Icc.mpr hI.order).image _) ?_
    rintro _ ⟨u, _, rfl⟩
    exact le_max_left _ _
  have hbsq : ∀ i ∈ S₀, ∀ j ∈ nr i, I.pb E back (z i) (z j) ^ 2 ≤
      2 * Q ^ 2 * (I.pb E back (z i) (z j) ^ 2 / I.pu E back (z i) (z j)) := by
    intro i hi j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hjS : j ∈ S₀ := mem_of_mem_erase hj1
    have hpr0 : 0 < I.pr E back (z i) (z j) := hε.trans_le (hpr i j)
    have hu0 : 0 < I.pu E back (z i) (z j) := by
      unfold Step.pu
      exact lt_of_lt_of_le (div_pos hpr0 (hIh ▸ h0)) (le_max_right _ _)
    have huQ : I.pu E back (z i) (z j) ≤ 2 * Q ^ 2 := by
      have hL2 : logScale N ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hLQ 2
      unfold Step.pu
      refine max_le ?_ ?_
      · refine (norm_sub_le _ _).trans ?_
        have a1 := hprices.speed i hi
        have a2 := hprices.speed j hjS
        linarith
      · have : I.pr E back (z i) (z j) / I.h ≤ 1 := by
          rw [div_le_one (hIh ▸ h0)]
          exact le_trans hj2 hdh
        linarith
    rw [mul_div_assoc', le_div_iff₀ hu0]
    exact (mul_le_mul_of_nonneg_left huQ (sq_nonneg _)).trans_eq (by ring)
  have hβsq : ∑ i ∈ S, β i ^ 2 ≤ 2 * Q ^ 4 * h := by
    refine (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans ?_
    have h2 : ∀ i ∈ S₀, β i ^ 2 ≤ Q * (2 * Q ^ 2 * ∑ j ∈ nr i, I.pb E back (z i) (z j) ^ 2 / I.pu E back (z i) (z j)) := by
      intro i hi
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul ((hprices.degree i hi).trans hΛ) ?_ (sum_nonneg fun _ _ => sq_nonneg _) hQ0)
      rw [mul_sum]
      exact sum_le_sum (hbsq i hi)
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum, ← mul_sum]
    have h3 := hprices.sum₁
    rw [hIh] at h3
    have h4 := h3.trans (mul_le_mul_of_nonneg_right hΛ h0.le)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hQ0).trans_eq (by ring)
  have hA : ∑ i ∈ S, s i * β i ≤ 2 * Q ^ 3 * h := by
    have h2 := sum_mul_sq_le_sq_mul_sq S s β
    have h3 : (∑ i ∈ S, s i * β i) ^ 2 ≤ (2 * Q ^ 3 * h) ^ 2 := by
      refine h2.trans ((mul_le_mul hsS hβsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
      have h4 : Q ^ 5 ≤ Q ^ 6 := pow_le_pow_right₀ hQ (by norm_num)
      have h5 : 0 ≤ h ^ 2 := sq_nonneg h
      have h6 := mul_le_mul_of_nonneg_right h4 h5
      have h7 : 0 ≤ Q ^ 6 * h ^ 2 := by positivity
      nlinarith only [h6, h7]
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
  have hB : ∑ i ∈ S, s i * γ i ≤ Q * Real.sqrt (N * h) := by
    have h2 := sum_mul_sq_le_sq_mul_sq S s γ
    have h3 : ∑ i ∈ S, γ i ^ 2 ≤ Q * N := (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans hfar
    have h4 : (∑ i ∈ S, s i * γ i) ^ 2 ≤ Q ^ 2 * ((N:ℝ) * h) :=
      h2.trans ((mul_le_mul hsS h3 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))
    have h5 := Real.le_sqrt_of_sq_le h4
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ0] at h5
  -- the common part of the row bound
  set M := wts_M Cf cf with hMd
  have hM0 : 0 ≤ M := wts_M_nonneg _ _
  set GP := 16 * Real.pi * M * y ^ 2 with hGP
  set GF := 16 * Real.pi * M * (scTau N ^ 2 + y ^ 2) with hGF
  set Mom := Q ^ 2 * pPlus (scH N) N with hMomd
  set κ := h * GP + C₄ * (h * y) + h * (Mom * (q * (2 / y ^ 2 + GF))) with hκ
  have hGF0 : 0 ≤ GF := by positivity
  have hGF1 : GF ≤ 32 * Real.pi * M := by
    have a1 : scTau N ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
    have a2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
    have a3 : 0 ≤ 16 * Real.pi * M := by positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add a1 a2) a3).trans_eq (by ring)
  have hκ1 : κ ≤ h * y * (Q ^ 2 * (48 * Real.pi * M + C₄ + 2)) := by
    have a1 : GP ≤ y * (16 * Real.pi * M) := by
      have : y ^ 2 ≤ y := by nlinarith only [hy0, hy1]
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
    have a2 : Mom * (q * (2 / y ^ 2 + GF)) ≤ Q ^ 2 * (y * (2 + 32 * Real.pi * M)) := by
      have a3 : q * pPlus (scH N) N = y ^ 3 := hy3.symm
      have a4 : Mom * (q * (2 / y ^ 2 + GF)) = Q ^ 2 * (y ^ 3 * (2 / y ^ 2 + GF)) := by
        rw [← a3, hMomd]; ring
      rw [a4]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have a5 : y ^ 3 * (2 / y ^ 2 + GF) = 2 * y + GF * y ^ 3 := by
        have a9 : y ^ 3 * (2 / y ^ 2) = 2 * y := by
          have hy' := hy0.ne'
          rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hy')]
          ring
        rw [mul_add, a9]
        ring
      have a6 : GF * y ^ 3 ≤ (32 * Real.pi * M) * y := by
        refine mul_le_mul hGF1 ?_ (by positivity) (by positivity)
        exact pow_le_of_le_one hy0.le hy1 (by norm_num)
      rw [a5]
      linarith only [a6]
    have a7 : GP ≤ Q ^ 2 * (y * (16 * Real.pi * M)) := a1.trans (le_mul_of_one_le_left (by positivity) hQ21)
    have a8 : C₄ * y ≤ Q ^ 2 * (C₄ * y) := le_mul_of_one_le_left (mul_nonneg hC₄ hy0.le) hQ21
    have a9 : κ = h * (GP + C₄ * y + Mom * (q * (2 / y ^ 2 + GF))) := by rw [hκ]; ring
    rw [a9, mul_assoc h y]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    exact (add_le_add (add_le_add a7 a8) a2).trans_eq (by ring)
  have hP0 : 0 ≤ pPlus (scH N) N := by
    have h3 := (wts_mu hN).1
    have h4 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
    exact mul_nonneg (by linarith only [h4]) (by linarith only [h3])
  have hκ0 : 0 ≤ κ := by
    have hMom0 : 0 ≤ Mom := mul_nonneg (sq_nonneg _) hP0
    have hGP0 : 0 ≤ GP := by positivity
    have h5 : 0 ≤ q * (2 / y ^ 2 + GF) := mul_nonneg hq0 (add_nonneg (by positivity) hGF0)
    exact add_nonneg (add_nonneg (mul_nonneg h0.le hGP0) (mul_nonneg hC₄ (mul_nonneg h0.le hy0.le)))
      (mul_nonneg h0.le (mul_nonneg hMom0 h5))
  -- the row bound
  set R := fun i => 32 * β i + 4 * y * h * γ i + κ with hRd
  have hR : ∀ i ∈ S, (∫ u in I.a..I.b, ‖wts_W E χ (fun u j => (I.ref E Z back u j).1) S u i‖) ≤ R i := by
    intro i hi
    have hb := wts_row_bound E hE χ I hI (hIh ▸ hI.length) (hIh ▸ h0) Z back S₀ S hS hy0 hk hε hτ hqN hεd hdw hrow hMom i hi
    refine hb.trans (le_of_eq ?_)
    rw [hIh]
    simp only [hRd, hβ, hγ, hnr, hκ, hGP, hGF, hMd, hMomd, hqd, ← hyd, ← hz, hIh]
    ring
  have hmain := wts_diff E hE χ I hI (hIh ▸ h1) (hIh ▸ hI.length) (hIh ▸ h0.le) Z hZ back S hk hε hτ hqN s
    (fun i hi => hs i (hS hi)) (fun i hi => hsnn i (hS hi)) hsmax hsm0 hR hFd
  rw [hIh] at hmain
  refine hmain.trans ?_
  have hsum : ∑ i ∈ S, s i * R i ≤ Q ^ 3 * (64 + 4 + (48 * Real.pi * M + C₄ + 2)) * h * (1 + y * Real.sqrt (N * h)) := by
    have he : ∑ i ∈ S, s i * R i = 32 * (∑ i ∈ S, s i * β i) + 4 * y * h * (∑ i ∈ S, s i * γ i) + κ * Ssum := by
      rw [hSsd, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [hRd]; ring
    rw [he]
    set Y := y * Real.sqrt (N * h) with hY
    have hY0 : 0 ≤ Y := mul_nonneg hy0.le (Real.sqrt_nonneg _)
    set K1 := 48 * Real.pi * M + C₄ + 2 with hK1
    have hK10 : 0 ≤ K1 := by positivity
    have t1 : 32 * (∑ i ∈ S, s i * β i) ≤ Q ^ 3 * h * 64 := by
      linarith only [hA]
    have t2 : 4 * y * h * (∑ i ∈ S, s i * γ i) ≤ Q ^ 3 * h * (4 * Y) := by
      have a1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4 * y * h by positivity)
      refine a1.trans ?_
      have a2 : 4 * y * h * (Q * Real.sqrt (N * h)) = Q * (h * (4 * Y)) := by rw [hY]; ring
      rw [a2, mul_assoc]
      exact mul_le_mul_of_nonneg_right hQQ3 (mul_nonneg h0.le (mul_nonneg (by norm_num) hY0))
    have t3 : κ * Ssum ≤ Q ^ 3 * h * (K1 * Y) := by
      refine (mul_le_mul hκ1 hSsum hSs0 (mul_nonneg (mul_nonneg h0.le hy0.le) (mul_nonneg (sq_nonneg _) hK10))).trans_eq ?_
      rw [hY]; ring
    have t4 : 0 ≤ Q ^ 3 * h := mul_nonneg (pow_nonneg hQ0 _) h0.le
    have t5 : 0 ≤ Q ^ 3 * h * (64 * Y + 4 + K1) := mul_nonneg t4 (by positivity)
    nlinarith only [t1, t2, t3, t5]
  have hG : 9 * M * (2 * (3 * ballVol * (2 * scTau N))) * h * h * Ssum ≤
      Q ^ 3 * (108 * M * ballVol) * h * (1 + y * Real.sqrt (N * h)) := by
    have hb : 0 ≤ ballVol := measureReal_nonneg
    have hty : scTau N * h ≤ y := hτh.trans hDy
    have a1 : 9 * M * (2 * (3 * ballVol * (2 * scTau N))) * h * h * Ssum = (108 * M * ballVol) * h * (scTau N * h) * Ssum := by ring
    rw [a1]
    have a2 : (108 * M * ballVol) * h * (scTau N * h) * Ssum ≤ (108 * M * ballVol) * h * y * (Q * Real.sqrt (N * h)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hty (by positivity)) hSsum hSs0 (mul_nonneg (mul_nonneg (by positivity) h0.le) hy0.le)
    refine a2.trans ?_
    have a3 : (108 * M * ballVol) * h * y * (Q * Real.sqrt (N * h)) = Q * ((108 * M * ballVol) * h * (y * Real.sqrt (N * h))) := by ring
    have a4 : Q ^ 3 * (108 * M * ballVol) * h * (1 + y * Real.sqrt (N * h)) =
        Q ^ 3 * ((108 * M * ballVol) * h * (1 + y * Real.sqrt (N * h))) := by ring
    rw [a3, a4]
    have a5 : 0 ≤ y * Real.sqrt (N * h) := mul_nonneg hy0.le (Real.sqrt_nonneg _)
    refine mul_le_mul hQQ3 (mul_le_mul_of_nonneg_left (by linarith only) (by positivity)) ?_ (pow_nonneg hQ0 _)
    exact mul_nonneg (mul_nonneg (by positivity) h0.le) a5
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have e1 : Cf * sm * Fd = Cf * (Q * Real.sqrt h * Fd) := by rw [hsm]; ring
  have e2 : 9 * Cf * (M * (2 * (3 * ballVol * (2 * scTau N)))) * h * h * Ssum = Cf * (9 * M * (2 * (3 * ballVol * (2 * scTau N))) * h * h * Ssum) := by ring
  rw [e1, e2, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hCf
  refine (add_le_add (add_le_add hsum le_rfl) hG).trans (le_of_eq ?_)
  ring

end ChaosF.Proofs
