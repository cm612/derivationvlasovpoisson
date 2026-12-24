module

public import RepulsiveChaos.Restart.Shell.Taylor.FlowDisplacement
public import RepulsiveChaos.Restart.Shell.Taylor.LagAlgebra
public import RepulsiveChaos.Restart.Shell.Taylor.TaylorAlong
public import RepulsiveChaos.Restart.Shell.Taylor.KernelTaylor
public import RepulsiveChaos.Restart.Shell.Taylor.RowC2

/-! TS4: second-order remainder of the pair term at one lag, off the kernel sphere. The four error
terms of `pair_taylor_algebra` are bounded by the flow displacement (`flow_displacement`), the
kernel Taylor bound (`shell_kernel_taylor`), the score Lipschitz and Taylor bounds, and the
velocity bound `min 1 (r+|V|)`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

lemma min1_add_le {ℓ r V : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) (hV : 0 ≤ V) :
    min 1 (ℓ + V) ≤ ℓ + min 1 (r + V) := by
  rcases le_total (r + V) 1 with h | h
  · rw [min_eq_right h]
    have := min_le_right 1 (ℓ + V)
    linarith
  · rw [min_eq_left h]
    have := min_le_left 1 (ℓ + V)
    linarith

lemma score_diff_bound {C ℓ r V Sn pn : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) (hV : 0 ≤ V)
    (h2 : Sn ≤ 2 * C) (h1 : Sn ≤ C * pn) (hp : pn ≤ 6 * ℓ + V) :
    Sn ≤ 14 * C * (ℓ + min 1 (r + V)) := by
  have hmin : Sn ≤ C * min 2 (6 * ℓ + V) := by
    rw [mul_min_of_nonneg _ _ hC]
    exact le_min (by linarith) (h1.trans (mul_le_mul_of_nonneg_left hp hC))
  have hA := shell_min_aux (Cball := 6) (r := ℓ) (V := V) (by norm_num) hℓ hV
  have hB := min1_add_le hℓ hr hV
  calc Sn ≤ C * min 2 (6 * ℓ + V) := hmin
    _ ≤ C * (2 * (1 + 6) * min 1 (ℓ + V)) := mul_le_mul_of_nonneg_left hA hC
    _ ≤ C * (2 * (1 + 6) * (ℓ + min 1 (r + V))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 14 * C * (ℓ + min 1 (r + V)) := by ring



/-- Final algebra of the four pair error terms. -/
lemma lag_pair_alg {C Bk Ks Λ w ℓ m M2 ct : ℝ} (hC : 0 ≤ C) (hBk : 0 ≤ Bk) (hKs : 0 ≤ Ks)
    (hΛ : 0 ≤ Λ) (hw : 0 ≤ w) (hℓ : 0 ≤ ℓ) (hm : 0 ≤ m) (hM2 : 0 < M2) (hct : 0 ≤ ct) :
    126*C*Bk*(ℓ+m)*w^2/M2 + 14*C*(ℓ+m)*Λ*Ks*w^2/M2 + C*Λ^2*Ks*w^2*ℓ/M2
      + 2*C*(Λ+Λ^2)*Ks*w^2*ℓ/M2 + 42*C*Bk*(ℓ+m)*w*ct/M2 ≤
      (1 + C*(168*Bk+14*Λ*Ks+Λ^2*Ks+2*(Λ+Λ^2)*Ks))/M2*(w^2*(ℓ+m) + w*(ℓ+m)*ct) := by
  have a1 : 0 ≤ C*Bk*w^2*(ℓ+m) := by
    have := mul_nonneg (mul_nonneg hC hBk) (sq_nonneg w); exact mul_nonneg this (by linarith)
  have a2 : 0 ≤ C*(Λ^2*Ks + 2*(Λ+Λ^2)*Ks)*w^2*m := by
    have h1 : 0 ≤ Λ^2*Ks + 2*(Λ+Λ^2)*Ks := by
      have := mul_nonneg (sq_nonneg Λ) hKs
      have := mul_nonneg (add_nonneg hΛ (sq_nonneg Λ)) hKs
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hC h1) (sq_nonneg w)) hm
  have a3 : 0 ≤ C*(126*Bk+14*Λ*Ks+Λ^2*Ks+2*(Λ+Λ^2)*Ks)*w*(ℓ+m)*ct := by
    have h1 : 0 ≤ 126*Bk+14*Λ*Ks+Λ^2*Ks+2*(Λ+Λ^2)*Ks := by
      have := mul_nonneg hΛ hKs
      have := mul_nonneg (sq_nonneg Λ) hKs
      have := mul_nonneg (add_nonneg hΛ (sq_nonneg Λ)) hKs
      nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC h1) hw) (by linarith)) hct
  have a4 : 0 ≤ w^2*(ℓ+m) := mul_nonneg (sq_nonneg w) (by linarith)
  have a5 : 0 ≤ w*(ℓ+m)*ct := mul_nonneg (mul_nonneg hw (by linarith)) hct
  have hnum : 126*C*Bk*(ℓ+m)*w^2 + 14*C*(ℓ+m)*Λ*Ks*w^2 + C*Λ^2*Ks*w^2*ℓ
      + 2*C*(Λ+Λ^2)*Ks*w^2*ℓ + 42*C*Bk*(ℓ+m)*w*ct ≤
      (1 + C*(168*Bk+14*Λ*Ks+Λ^2*Ks+2*(Λ+Λ^2)*Ks))*(w^2*(ℓ+m) + w*(ℓ+m)*ct) := by
    nlinarith [a1, a2, a3, a4, a5]
  calc 126*C*Bk*(ℓ+m)*w^2/M2 + 14*C*(ℓ+m)*Λ*Ks*w^2/M2 + C*Λ^2*Ks*w^2*ℓ/M2
      + 2*C*(Λ+Λ^2)*Ks*w^2*ℓ/M2 + 42*C*Bk*(ℓ+m)*w*ct/M2
        = (126*C*Bk*(ℓ+m)*w^2 + 14*C*(ℓ+m)*Λ*Ks*w^2 + C*Λ^2*Ks*w^2*ℓ
            + 2*C*(Λ+Λ^2)*Ks*w^2*ℓ + 42*C*Bk*(ℓ+m)*w*ct)/M2 := by ring
    _ ≤ ((1 + C*(168*Bk+14*Λ*Ks+Λ^2*Ks+2*(Λ+Λ^2)*Ks))*(w^2*(ℓ+m) + w*(ℓ+m)*ct))/M2 :=
        div_le_div_of_nonneg_right hnum hM2.le
    _ = (1 + C*(168*Bk+14*Λ*Ks+Λ^2*Ks+2*(Λ+Λ^2)*Ks))/M2*(w^2*(ℓ+m) + w*(ℓ+m)*ct) := by ring

set_option maxHeartbeats 1600000 in
/-- (TS4) Second-order remainder of the pair term at one lag, off the kernel sphere. -/
theorem lag_pair_remainder (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ z z' e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
        ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N →
        let w := (‖e‖+‖e'‖)/shellEll δ N late sh.r
        let S := score f (t+u)
        let p := φ (t+u) t z
        let q := φ (t+u) t z'
        let d := flowLin N φ t u z e
        let d' := flowLin N φ t u z' e'
        |pairScore f sh.kernel (t+u) (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e')) -
            pairScore f sh.kernel (t+u) p q -
            (inner ℝ (fderiv ℝ S p d - fderiv ℝ S q d') (sh.kernel (p.1-q.1)) +
              inner ℝ (S p - S q) (fderiv ℝ sh.kernel (p.1-q.1) (d.1-d'.1)))| ≤
          B/(max sh.r (coreRadius δ N))^2*
            (w^2*(if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0) +
             w*(if sh.crossesCore = true ∧ |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0)) := by
  obtain ⟨Λ, hΛ1, N₀f, hflow⟩ := flow_displacement δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ'
  obtain ⟨Bk, hBk, hKT⟩ := shell_kernel_taylor δ σ Csh
  have hΛ0 : 0 ≤ Λ := by linarith
  have hKs0 : 0 ≤ Csh := hCsh.le
  refine ⟨1 + |Cdata| * (168 * Bk + 14 * Λ * Csh + Λ^2 * Csh + 2 * (Λ + Λ^2) * Csh),
    1 / (12 * (1 + Λ)), ?_, ?_, ?_, N₀f, ?_⟩
  · have h1 : 0 ≤ 168 * Bk + 14 * Λ * Csh + Λ^2 * Csh + 2 * (Λ + Λ^2) * Csh := by
      have := mul_nonneg hΛ0 hKs0
      have := mul_nonneg (sq_nonneg Λ) hKs0
      have := mul_nonneg (add_nonneg hΛ0 (sq_nonneg Λ)) hKs0
      nlinarith
    have := mul_nonneg (abs_nonneg Cdata) h1
    linarith
  · apply div_pos one_pos; linarith
  · rw [div_le_one (by linarith)]; linarith
  intro N f φ t late sh hN hS u hu z z' e e' hw hX
  dsimp only
  unfold relRefPos at hX
  unfold relRefPos relRefVel
  obtain ⟨hr0, hrR, -, -, -, hsupp, hKb, hcr, hsmall, -, -, hderiv, -⟩ := hS.valid
  have hf := hS.data
  have hC0 : 0 ≤ Cdata := hf.C_pos.le
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hS.two_le
  have hN1r : (1:ℝ) ≤ N := by linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hR0 : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos hNpos _
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hNpos _
  have hτ1 : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hLav : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLpos : 0 < lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLav hτ1
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hℓpos : 0 < shellEll δ N late sh.r := by unfold shellEll; exact div_pos hr0 hLpos
  have hℓL : shellEll δ N late sh.r * lagEnd δ N late = sh.r := by
    unfold shellEll; field_simp
  have hℓr : sh.r ≤ shellEll δ N late sh.r := by nlinarith only [hℓL, mul_nonneg hℓpos.le (sub_nonneg.2 hL1)]
  have hℓ1 : shellEll δ N late sh.r ≤ 1 := by nlinarith only [hℓL, hrL, hLpos]
  obtain ⟨hs, hf1, hf2, hf3, hf4, hf5⟩ := hflow N f φ t late sh hN hS u hu z e
  obtain ⟨-, hg1, hg2, hg3, hg4, hg5⟩ := hflow N f φ t late sh hN hS u hu z' e'
  set ℓ := shellEll δ N late sh.r with hℓdef
  set L := lagEnd δ N late with hLdef
  set w := (‖e‖ + ‖e'‖) / ℓ with hwdef
  have hwℓ : w * ℓ = ‖e‖ + ‖e'‖ := div_mul_cancel₀ _ hℓpos.ne'
  have hw0 : 0 ≤ w := div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hℓpos.le
  have hw12 : w * (12 * (1 + Λ)) ≤ 1 := (le_div_iff₀ (by linarith : (0:ℝ) < 12 * (1 + Λ))).1 hw
  have hw1 : w ≤ 1 / 12 := by nlinarith only [hw12, hw0, hΛ0, mul_nonneg hw0 hΛ0]
  have hwΛ : (3 + Λ) * w ≤ 1 := by nlinarith only [hw12, mul_nonneg hw0 hΛ0]
  set p := φ (t+u) t z with hpdef
  set q := φ (t+u) t z' with hqdef
  set p' := φ (t+u) t (z + stepUnscale N e) with hp'def
  set q' := φ (t+u) t (z' + stepUnscale N e') with hq'def
  set d := flowLin N φ t u z e with hddef
  set d' := flowLin N φ t u z' e' with hd'def
  set S := score f (t+u) with hSdef
  rw [abs_of_nonneg hC0]
  set M2 := (max sh.r (coreRadius δ N))^2 with hM2
  have hM2pos : 0 < M2 := pow_pos (lt_of_lt_of_le hr0 (le_max_left _ _)) 2
  have hSLip : ∀ a b : Phase, ‖S a - S b‖ ≤ Cdata * ‖a - b‖ := fun a b => shell_score_lip hf hs a b
  have hSb : ∀ a : Phase, ‖S a‖ ≤ Cdata := fun a => shell_score_norm_le hf hs a
  have hsc3 : ContDiff ℝ 3 (score f (t+u)) :=
    (outer_score_smooth hf).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hs, mem_univ z⟩)
  have hS2 : ContDiff ℝ 2 (score f (t+u)) := hsc3.of_le (by norm_num)
  have hCs : ∀ i : ℕ, i ≤ 2 → ∀ z : Phase, ‖iteratedFDeriv ℝ i (score f (t+u)) z‖ ≤ Cdata := by
    intro i hi z
    have h := hf.field_score_derivatives (t+u) hs z i (by omega)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hTp := taylor_along (score f (t+u)) hS2 (A := Cdata)
    (fun z => hCs 1 (by norm_num) z) (fun z => hCs 2 le_rfl z) p p' d
  have hTq := taylor_along (score f (t+u)) hS2 (A := Cdata)
    (fun z => hCs 1 (by norm_num) z) (fun z => hCs 2 le_rfl z) q q' d'
  -- displacement of the kernel argument
  have hh : ‖(p'.1 - q'.1) - (p.1 - q.1)‖ ≤ 3 * sh.r * w := by
    have e1 : (p'.1 - q'.1) - (p.1 - q.1) = (p' - p).1 - (q' - q).1 := by
      simp only [Prod.fst_sub]; abel
    rw [e1]
    calc ‖(p' - p).1 - (q' - q).1‖ ≤ ‖(p' - p).1‖ + ‖(q' - q).1‖ := norm_sub_le _ _
      _ ≤ 3 * L * ‖e‖ + 3 * L * ‖e'‖ := add_le_add hf1 hg1
      _ = 3 * sh.r * w := by linear_combination (-3 * L) * hwℓ + (3 * w) * hℓL
  have hhw : 3 * sh.r * w ≤ sh.r / 4 := by nlinarith only [mul_le_mul_of_nonneg_left hw1 hr0.le]
  have hV : ‖(p'.2 - q'.2) - (p.2 - q.2)‖ ≤ Λ * (‖e‖ + ‖e'‖) := by
    have e2 : (p'.2 - q'.2) - (p.2 - q.2) = (p' - p).2 - (q' - q).2 := by
      simp only [Prod.snd_sub]; abel
    rw [e2]
    calc ‖(p' - p).2 - (q' - q).2‖ ≤ ‖(p' - p).2‖ + ‖(q' - q).2‖ := norm_sub_le _ _
      _ ≤ ‖p' - p‖ + ‖q' - q‖ := add_le_add (norm_snd_le _) (norm_snd_le _)
      _ ≤ Λ * ‖e‖ + Λ * ‖e'‖ := add_le_add hf2 hg2
      _ = Λ * (‖e‖ + ‖e'‖) := by ring
  have hVl : Λ * (‖e‖ + ‖e'‖) = Λ * w * ℓ := by rw [← hwℓ]; ring
  have hfin : 5 * sh.r + 3 * sh.r * w + Λ * w * ℓ ≤ 6 * ℓ := by
    nlinarith only [hℓr, mul_le_mul_of_nonneg_right hℓr hw0, mul_le_mul_of_nonneg_right hwΛ hℓpos.le]
  have hXp : ‖p'.1 - q'.1‖ ≤ ‖p.1 - q.1‖ + ‖(p'.1 - q'.1) - (p.1 - q.1)‖ := by
    have hxh : (p.1 - q.1) + ((p'.1 - q'.1) - (p.1 - q.1)) = p'.1 - q'.1 := by abel
    have h1 := norm_add_le (p.1 - q.1) ((p'.1 - q'.1) - (p.1 - q.1))
    rw [hxh] at h1; exact h1
  have hVp : ‖p'.2 - q'.2‖ ≤ ‖p.2 - q.2‖ + ‖(p'.2 - q'.2) - (p.2 - q.2)‖ := by
    have hxh : (p.2 - q.2) + ((p'.2 - q'.2) - (p.2 - q.2)) = p'.2 - q'.2 := by abel
    have h1 := norm_add_le (p.2 - q.2) ((p'.2 - q'.2) - (p.2 - q.2))
    rw [hxh] at h1; exact h1
  have hBnn : 0 ≤ 1 + Cdata * (168 * Bk + 14 * Λ * Csh + Λ ^ 2 * Csh + 2 * (Λ + Λ ^ 2) * Csh) := by
    have h1 : 0 ≤ 168 * Bk + 14 * Λ * Csh + Λ ^ 2 * Csh + 2 * (Λ + Λ ^ 2) * Csh := by
      have := mul_nonneg hΛ0 hKs0
      have := mul_nonneg (sq_nonneg Λ) hKs0
      have := mul_nonneg (add_nonneg hΛ0 (sq_nonneg Λ)) hKs0
      nlinarith
    have := mul_nonneg hC0 h1
    linarith
  have hm0 : 0 ≤ min 1 (sh.r + ‖p.2 - q.2‖) := le_min zero_le_one (add_nonneg hr0.le (norm_nonneg _))
  have hvalnn : 0 ≤ ℓ + min 1 (sh.r + ‖p.2 - q.2‖) := add_nonneg hℓpos.le hm0
  unfold pairScore
  by_cases hcase : ‖p.1 - q.1‖ ≤ 5 * sh.r
  · -- main case: the kernel argument is within `5 r`
    have hpq : ‖p' - q'‖ ≤ 6 * ℓ + ‖p.2 - q.2‖ := by
      have hsp := shell_phase_norm_sub_le p' q'
      linarith
    have hSig : ‖S p' - S q'‖ ≤ 14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖)) := by
      apply score_diff_bound hC0 hℓpos.le hr0.le (norm_nonneg _)
      · have := norm_sub_le (S p') (S q')
        linarith [hSb p', hSb q']
      · exact hSLip p' q'
      · exact hpq
    have hvis : ‖p.1 - q.1‖ ≤ ball * sh.r := by
      have : 5 * sh.r ≤ ball * sh.r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith
    rw [ite_eq_left hvis]
    set Xk := p.1 - q.1 with hXk
    set Xp := p'.1 - q'.1 with hXp'
    set Hk := Xp - Xk with hHk
    have hM2' : M2 ≠ 0 := hM2pos.ne'
    have hr0' : sh.r ≠ 0 := hr0.ne'
    have TS1 := pair_taylor_algebra (S p - S q) (S p' - S q') (fderiv ℝ S p d) (fderiv ℝ S q d')
      (sh.kernel Xk) (sh.kernel Xp) (fderiv ℝ sh.kernel Xk) Hk (d.1 - d'.1)
    refine le_trans TS1 ?_
    have hcrx : sh.crossesCore = true → ‖Xk‖ ≠ sh.r := fun hc h => hX (h.trans (hcr.1 hc))
    have hK6 := hKT N sh hS.valid Xk Hk hcrx (hh.trans hhw)
    have hxh : Xk + Hk = Xp := by rw [hHk]; abel
    rw [hxh, ite_eq_left hcase, mul_one, ← hM2] at hK6
    have hA : ‖fderiv ℝ sh.kernel Xk‖ ≤ Csh / (sh.r * M2) := by
      by_cases hsm : ‖Xk‖ < sh.r / 4
      · have hev : sh.kernel =ᶠ[𝓝 Xk] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsm] with y hy
          exact hsmall y hy
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
        exact div_nonneg hCsh.le (mul_nonneg hr0.le hM2pos.le)
      · have hX0 : Xk ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hsm; exact hsm (by linarith)
        have hd1 := hderiv Xk hX0 hX 1 (by norm_num)
        rw [norm_iteratedFDeriv_one, pow_one] at hd1
        exact hd1
    have hK0 : ‖sh.kernel Xk‖ ≤ Csh / M2 := hKb Xk
    have hq1 : ‖Hk‖ ^ 2 / (sh.r ^ 2 * M2) ≤ 9 * w ^ 2 / M2 := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hr0 2) hM2pos) hM2pos]
      have hsq : ‖Hk‖ ^ 2 ≤ (3 * sh.r * w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      nlinarith only [mul_le_mul_of_nonneg_right hsq hM2pos.le]
    obtain ⟨ct, hct⟩ : ∃ ct : ℝ, ct = if sh.crossesCore = true ∧ |‖Xk‖ - sh.r| ≤ ball * sh.r * w ∧ ‖Xk‖ ≤ ball * sh.r then 1 else 0 := ⟨_, rfl⟩
    have hct0 : 0 ≤ ct := by rw [hct]; split_ifs <;> norm_num
    have hcross_eq : (if sh.crossesCore = true ∧ |‖Xk‖ - sh.r| ≤ ball * sh.r * w ∧ ‖Xk‖ ≤ ball * sh.r then ℓ + min 1 (sh.r + ‖p.2 - q.2‖) else 0) = (ℓ + min 1 (sh.r + ‖p.2 - q.2‖)) * ct := by
      rw [hct]; split_ifs <;> ring
    rw [hcross_eq]
    have hq2 : (if sh.crossesCore = true ∧ |‖Xk‖ - sh.r| ≤ ‖Hk‖ then (1:ℝ) else 0) * ‖Hk‖ / (sh.r * M2) ≤ 3 * w / M2 * ct := by
      by_cases hco : sh.crossesCore = true ∧ |‖Xk‖ - sh.r| ≤ ‖Hk‖
      · have hct' : sh.crossesCore = true ∧ |‖Xk‖ - sh.r| ≤ ball * sh.r * w ∧ ‖Xk‖ ≤ ball * sh.r :=
          ⟨hco.1, le_trans hco.2 (le_trans hh (by nlinarith only [mul_nonneg (mul_nonneg hr0.le hw0) (by linarith : (0:ℝ) ≤ ball - 3)])), hvis⟩
        rw [ite_eq_left hco, one_mul, hct, ite_eq_left hct', mul_one, div_le_div_iff₀ (mul_pos hr0 hM2pos) hM2pos]
        nlinarith only [mul_le_mul_of_nonneg_right hh hM2pos.le]
      · rw [ite_eq_right hco, zero_mul, zero_div, hct]
        exact mul_nonneg (div_nonneg (by linarith) hM2pos.le) (by split_ifs <;> norm_num)
    have hT1 : ‖S p' - S q'‖ * ‖sh.kernel Xp - sh.kernel Xk - fderiv ℝ sh.kernel Xk Hk‖ ≤
        (14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖))) * (Bk * (9 * w ^ 2 / M2 + 3 * w / M2 * ct)) := by
      apply mul_le_mul hSig _ (norm_nonneg _)
      · exact mul_nonneg (mul_nonneg (by norm_num) hC0) hvalnn
      · calc ‖sh.kernel Xp - sh.kernel Xk - fderiv ℝ sh.kernel Xk Hk‖
            ≤ Bk * (‖Hk‖ ^ 2 / (sh.r ^ 2 * M2) + (if sh.crossesCore = true ∧ |‖Xk‖ - sh.r| ≤ ‖Hk‖ then (1:ℝ) else 0) * ‖Hk‖ / (sh.r * M2)) := hK6
          _ ≤ Bk * (9 * w ^ 2 / M2 + 3 * w / M2 * ct) := mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) hBk.le
    have hΔ : ‖Hk - (d.1 - d'.1)‖ ≤ Λ * w ^ 2 * sh.r ^ 2 := by
      have e3 : Hk - (d.1 - d'.1) = (p' - p - d).1 - (q' - q - d').1 := by
        simp only [hHk, hXp', hXk, Prod.fst_sub]; abel
      rw [e3]
      have h1 : ‖(p' - p - d).1 - (q' - q - d').1‖ ≤ Λ * L ^ 2 * ‖e‖ ^ 2 + Λ * L ^ 2 * ‖e'‖ ^ 2 :=
        (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans hf5) ((norm_fst_le _).trans hg5))
      have h2 : ‖e‖ ^ 2 + ‖e'‖ ^ 2 ≤ (w * ℓ) ^ 2 := by
        rw [hwℓ]; nlinarith only [norm_nonneg e, norm_nonneg e', mul_nonneg (norm_nonneg e) (norm_nonneg e')]
      have h3 : Λ * L ^ 2 * (‖e‖ ^ 2 + ‖e'‖ ^ 2) ≤ Λ * L ^ 2 * (w * ℓ) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hΛ0 (sq_nonneg L))
      have h4 : Λ * L ^ 2 * (w * ℓ) ^ 2 = Λ * w ^ 2 * sh.r ^ 2 := by
        linear_combination (Λ * w ^ 2 * (ℓ * L + sh.r)) * hℓL
      nlinarith only [h1, h3, h4]
    have hT2 : ‖S p' - S q'‖ * (‖fderiv ℝ sh.kernel Xk‖ * ‖Hk - (d.1 - d'.1)‖) ≤
        (14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖))) * (Csh / (sh.r * M2) * (Λ * w ^ 2 * sh.r ^ 2)) :=
      mul_le_mul hSig (mul_le_mul hA hΔ (norm_nonneg _) (div_nonneg hCsh.le (mul_nonneg hr0.le hM2pos.le)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) hC0) hvalnn)
    have hT2n : (14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖))) * (Csh / (sh.r * M2) * (Λ * w ^ 2 * sh.r ^ 2))
        ≤ 14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖)) * Λ * Csh * w ^ 2 / M2 := by
      have e : (14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖))) * (Csh / (sh.r * M2) * (Λ * w ^ 2 * sh.r ^ 2))
          = 14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖)) * Λ * Csh * w ^ 2 * sh.r / M2 := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hM2pos.le
      have hr1 : sh.r ≤ 1 := le_trans hℓr hℓ1
      have hnn : 0 ≤ 14 * Cdata * (ℓ + min 1 (sh.r + ‖p.2 - q.2‖)) * Λ * Csh * w ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hvalnn) hΛ0) hCsh.le) (sq_nonneg w)
      exact mul_le_of_le_one_right hnn hr1
    have hS3 : ‖(S p' - S q') - (S p - S q)‖ ≤ Cdata * (Λ * (‖e‖ + ‖e'‖)) := by
      have e5 : (S p' - S q') - (S p - S q) = (S p' - S p) - (S q' - S q) := by abel
      rw [e5]
      calc ‖(S p' - S p) - (S q' - S q)‖ ≤ ‖S p' - S p‖ + ‖S q' - S q‖ := norm_sub_le _ _
        _ ≤ Cdata * ‖p' - p‖ + Cdata * ‖q' - q‖ := add_le_add (hSLip p' p) (hSLip q' q)
        _ ≤ Cdata * (Λ * ‖e‖) + Cdata * (Λ * ‖e'‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hf2 hC0) (mul_le_mul_of_nonneg_left hg2 hC0)
        _ = Cdata * (Λ * (‖e‖ + ‖e'‖)) := by ring
    have hD3 : ‖d.1 - d'.1‖ ≤ Λ * w * sh.r := by
      calc ‖d.1 - d'.1‖ ≤ ‖d.1‖ + ‖d'.1‖ := norm_sub_le _ _
        _ ≤ Λ * L * ‖e‖ + Λ * L * ‖e'‖ := add_le_add hf3 hg3
        _ = Λ * L * (‖e‖ + ‖e'‖) := by ring
        _ = Λ * w * sh.r := by linear_combination (-(Λ * L)) * hwℓ + (Λ * w) * hℓL
    have hT3 : ‖(S p' - S q') - (S p - S q)‖ * (‖fderiv ℝ sh.kernel Xk‖ * ‖d.1 - d'.1‖) ≤
        (Cdata * (Λ * (‖e‖ + ‖e'‖))) * (Csh / (sh.r * M2) * (Λ * w * sh.r)) :=
      mul_le_mul hS3 (mul_le_mul hA hD3 (norm_nonneg _) (div_nonneg hCsh.le (mul_nonneg hr0.le hM2pos.le)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hC0 (mul_nonneg hΛ0 (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    have hT3n : (Cdata * (Λ * (‖e‖ + ‖e'‖))) * (Csh / (sh.r * M2) * (Λ * w * sh.r)) ≤
        Cdata * Λ ^ 2 * Csh * w ^ 2 * ℓ / M2 := by
      rw [← hwℓ]
      have e6 : Cdata * (Λ * (w * ℓ)) * (Csh / (sh.r * M2) * (Λ * w * sh.r))
          = Cdata * Λ ^ 2 * Csh * w ^ 2 * ℓ / M2 := by
        field_simp
      rw [e6]
    have hTpq : ‖(S p' - S q') - (S p - S q) - (fderiv ℝ S p d - fderiv ℝ S q d')‖ ≤
        Cdata * (Λ * L ^ 2 * ‖e‖ ^ 2 + (Λ * ‖e‖) ^ 2) + Cdata * (Λ * L ^ 2 * ‖e'‖ ^ 2 + (Λ * ‖e'‖) ^ 2) := by
      have e4 : (S p' - S q') - (S p - S q) - (fderiv ℝ S p d - fderiv ℝ S q d')
          = (S p' - S p - fderiv ℝ S p d) - (S q' - S q - fderiv ℝ S q d') := by abel
      rw [e4]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact hTp.trans (mul_le_mul_of_nonneg_left (add_le_add hf5 (pow_le_pow_left₀ (norm_nonneg _) hf2 2)) hC0)
      · exact hTq.trans (mul_le_mul_of_nonneg_left (add_le_add hg5 (pow_le_pow_left₀ (norm_nonneg _) hg2 2)) hC0)
    have hL2 : L ^ 2 ≤ 1 := by nlinarith only [hL1, hLpos]
    have hX0 : 0 ≤ ‖e‖ ^ 2 + ‖e'‖ ^ 2 := by positivity
    have hsq2 : ‖e‖ ^ 2 + ‖e'‖ ^ 2 ≤ (w * ℓ) ^ 2 := by
      rw [hwℓ]; nlinarith only [norm_nonneg e, norm_nonneg e', mul_nonneg (norm_nonneg e) (norm_nonneg e')]
    have hk1 : Λ * L ^ 2 * (‖e‖ ^ 2 + ‖e'‖ ^ 2) ≤ Λ * (‖e‖ ^ 2 + ‖e'‖ ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hL2 (mul_nonneg hΛ0 hX0)]
    have hk4 := mul_le_mul_of_nonneg_left hsq2 (add_nonneg hΛ0 (sq_nonneg Λ))
    have hk3 : Λ * L ^ 2 * (‖e‖ ^ 2 + ‖e'‖ ^ 2) + Λ ^ 2 * (‖e‖ ^ 2 + ‖e'‖ ^ 2) ≤ (Λ + Λ ^ 2) * (w * ℓ) ^ 2 := by
      nlinarith only [hk1, hk4]
    have hk2 := mul_le_mul_of_nonneg_left hk3 hC0
    have hT4b : ‖(S p' - S q') - (S p - S q) - (fderiv ℝ S p d - fderiv ℝ S q d')‖ ≤
        Cdata * (Λ + Λ ^ 2) * (w * ℓ) ^ 2 := by
      nlinarith only [hTpq, hk2]
    have hT4 : ‖(S p' - S q') - (S p - S q) - (fderiv ℝ S p d - fderiv ℝ S q d')‖ * ‖sh.kernel Xk‖ ≤
        Cdata * (Λ + Λ ^ 2) * (w * ℓ) ^ 2 * (Csh / M2) :=
      mul_le_mul hT4b hK0 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC0 (add_nonneg hΛ0 (sq_nonneg Λ))) (sq_nonneg _))
    have hT4n : Cdata * (Λ + Λ ^ 2) * (w * ℓ) ^ 2 * (Csh / M2) ≤ 2 * Cdata * (Λ + Λ ^ 2) * Csh * w ^ 2 * ℓ / M2 := by
      have e7 : Cdata * (Λ + Λ ^ 2) * (w * ℓ) ^ 2 * (Csh / M2) = Cdata * (Λ + Λ ^ 2) * Csh * w ^ 2 * ℓ * ℓ / M2 := by
        field_simp
      rw [e7]
      apply div_le_div_of_nonneg_right _ hM2pos.le
      have hnn : 0 ≤ Cdata * (Λ + Λ ^ 2) * Csh * w ^ 2 * ℓ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (add_nonneg hΛ0 (sq_nonneg Λ))) hCsh.le) (sq_nonneg w)) hℓpos.le
      nlinarith only [mul_le_mul_of_nonneg_left hℓ1 hnn, hnn]
    have hfinal := lag_pair_alg (C := Cdata) (Bk := Bk) (Ks := Csh) (Λ := Λ) (w := w) (ℓ := ℓ)
      (m := min 1 (sh.r + ‖p.2 - q.2‖)) (M2 := M2) (ct := ct) hC0 hBk.le hCsh.le hΛ0 hw0 hℓpos.le hm0 hM2pos hct0
    have hT2' := hT2.trans hT2n
    have hT3' := hT3.trans hT3n
    have hT4' := hT4.trans hT4n
    refine le_trans (add_le_add (add_le_add (add_le_add hT1 hT2') hT3') hT4') ?_
    exact le_trans (le_of_eq (by ring)) (le_trans hfinal (le_of_eq (by ring)))
  · push Not at hcase
    have hX' : 4 * sh.r < ‖p'.1 - q'.1‖ := by
      have h1 : ‖p.1 - q.1‖ ≤ ‖p'.1 - q'.1‖ + ‖(p'.1 - q'.1) - (p.1 - q.1)‖ := by
        have := norm_sub_le (p'.1 - q'.1) ((p'.1 - q'.1) - (p.1 - q.1))
        rw [sub_sub_cancel] at this; exact this
      linarith [hh, hhw]
    have hK' : sh.kernel (p'.1 - q'.1) = 0 := hsupp _ hX'
    have hK0 : sh.kernel (p.1 - q.1) = 0 := hsupp _ (by linarith)
    have hfK : fderiv ℝ sh.kernel (p.1 - q.1) = 0 := by
      have hev : sh.kernel =ᶠ[𝓝 (p.1 - q.1)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 4 * sh.r < ‖p.1 - q.1‖ by linarith)] with y hy
        exact hsupp y hy
      rw [hev.fderiv_eq, fderiv_const_apply]
    rw [hK', hK0, hfK]
    refine le_trans (le_of_eq (show _ = (0:ℝ) by simp)) ?_
    apply mul_nonneg (div_nonneg hBnn (sq_nonneg _))
    apply add_nonneg
    · apply mul_nonneg (sq_nonneg _)
      split_ifs <;> first | exact hvalnn | exact le_refl _
    · apply mul_nonneg hw0
      split_ifs <;> first | exact hvalnn | exact le_refl _
end RepulsiveChaos
