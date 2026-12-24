module
public import RepulsiveChaos.Restart.Rest.Step.PairBudget

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- Uniform deterministic two-array inequality used by the RT assembly. -/
def PairRemainderLaw (B small Λ C₁ B' : ℝ) : Prop :=
∀ (ell J J' : ℝ) (hell : 0<ell) (hJ : 0≤J) (hJ' : 0≤J')
    (M M' : ℝ→ℝ)
    (hmono : MonotoneOn M (Ici 0))
    (hM0 : ∀ w,0≤w→0≤M w) (hM0' : ∀ w,0≤w→0≤M' w)
    (hMup : ∀ w,0≤w→M w≤B*J*w)
    (hMlo : ∀ w,0≤w→J*w*min w 1≤M w)
    (hMlo' : ∀ w,0≤w→J'*w*min w 1≤M' w)
    (P P' : ℝ) (hP : |P|≤B*J) (hP' : |P'|≤B*J')
    (g g' : Phase →L[ℝ] ℝ) (hg : ‖g‖≤B*J/ell) (hg' : ‖g'‖≤B*J/ell)
    (e e' eb eb' : Phase) (c c' cb cb' : Phase × ℝ)
    (R R' Rb Rb' : ℝ) (hR : 0≤R) (hR' : 0≤R') (hRb : 0≤Rb) (hRb' : 0≤Rb')
    (hkeep : c.2=0→‖e-c.1‖≤R) (hflag : c.2≠0→ell≤‖c‖)
    (hkeep' : c'.2=0→‖e'-c'.1‖≤R') (hflag' : c'.2≠0→ell≤‖c'‖)
    (hkeepb : cb.2=0→‖eb-cb.1‖≤Rb) (hflagb : cb.2≠0→ell≤‖cb‖)
    (hkeepb' : cb'.2=0→‖eb'-cb'.1‖≤Rb') (hflagb' : cb'.2≠0→ell≤‖cb'‖)
    (hcomp : ‖e‖+‖e'‖≤Λ*(‖eb‖+‖eb'‖))
    (hTaylor : (‖e‖+‖e'‖)/ell≤small →
      |P'-P-g e-g' e'|≤B*M ((‖e‖+‖e'‖)/ell)),
      |P'-P-g c.1-g' c'.1|≤B'*(M (C₁*‖c‖/ell)+M (C₁*‖c'‖/ell)+
        M' (C₁*‖cb‖/ell)+M' (C₁*‖cb'‖/ell)+(J/ell)*(R+R')+(J'/ell)*(Rb+Rb'))

set_option maxHeartbeats 600000 in
/-- The correct RT4 deterministic interface tests both endpoint arrays.
On small increments the forward Taylor expansion suffices; on large
increments the reverse coefficients and remainder pay for the displaced
primitive. The constants precede the pair and all its increments. -/
theorem pair_remainder_two_arrays (B small Λ : ℝ)
    (hB : 0<B) (hs : 0<small) (hs1 : small≤1) (hΛ : 1≤Λ) :
    ∃ C₁ B' : ℝ, 0<C₁ ∧ 0<B' ∧
    PairRemainderLaw B small Λ C₁ B' := by
  let K := 4*Λ/small+4
  let C₁ := 2*K
  let B' := 16*(1+B)^2*(1+K)
  have hK : 0<K := by unfold K;positivity
  have hC : 4≤C₁ := by unfold C₁ K; nlinarith only [div_nonneg (show 0≤4*Λ by positivity) hs.le]
  have hB' : 0<B' := by unfold B';positivity
  refine ⟨C₁,B',by linarith,hB',?_⟩
  intro ell J J' hell hJ hJ' M M' hmono hM0 hM0' hMup hMlo hMlo' P P' hP hP' g g' hg hg'
    e e' eb eb' c c' cb cb' R R' Rb Rb' hR hR' hRb hRb' hkeep hflag hkeep' hflag' hkeepb hflagb hkeepb' hflagb' hcomp hTaylor
  let w := (‖e‖+‖e'‖)/ell
  let F := M (C₁*‖c‖/ell)+M (C₁*‖c'‖/ell)
  let H := M' (C₁*‖cb‖/ell)+M' (C₁*‖cb'‖/ell)
  let A := (J/ell)*(R+R')
  let A' := (J'/ell)*(Rb+Rb')
  have hw : 0≤w := by unfold w;positivity
  have hF : 0≤F := add_nonneg (hM0 _ (by positivity)) (hM0 _ (by positivity))
  have hH : 0≤H := add_nonneg (hM0' _ (by positivity)) (hM0' _ (by positivity))
  have hA : 0≤A := by unfold A;positivity
  have hA' : 0≤A' := by unfold A';positivity
  have hnorm (g : Phase →L[ℝ] ℝ) (hg : ‖g‖≤B*J/ell) (x : Phase) : |g x|≤B*J/ell*‖x‖ :=
    (g.le_opNorm x).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hcost (v : Phase × ℝ) (hv : ell≤‖v‖) : J*(‖v‖/ell)≤M (C₁*‖v‖/ell) := by
    have hx := (one_le_div hell).mpr hv
    have hC0 : 1≤C₁ := by linarith
    have h1 := mul_le_mul_of_nonneg_right hC0 (show 0≤‖v‖/ell by positivity)
    rw [one_mul,← mul_div_assoc] at h1
    have hbig := hx.trans h1
    have hh := hMlo (C₁*‖v‖/ell) (by positivity)
    rw [min_eq_right hbig,mul_one] at hh
    exact (mul_le_mul_of_nonneg_left h1 hJ).trans hh
  have hlin (g : Phase →L[ℝ] ℝ) (hg : ‖g‖≤B*J/ell) (v : Phase × ℝ) :
      |g v.1|≤B*(J+M (C₁*‖v‖/ell)) := by
    have hx : ‖v.1‖≤‖v‖ := le_max_left _ _
    have h := (hnorm g hg v.1).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    by_cases hv : ell≤‖v‖
    · have hh := mul_le_mul_of_nonneg_left (hcost v hv) hB.le
      simp only [div_eq_mul_inv] at h hh ⊢
      nlinarith only [h,hh,mul_nonneg hB.le hJ]
    · have hh := mul_le_mul_of_nonneg_left ((div_le_one hell).mpr (le_of_not_ge hv)) (show 0≤B*J by positivity)
      have h0 := mul_nonneg hB.le (hM0 (C₁*‖v‖/ell) (by positivity))
      simp only [div_eq_mul_inv] at h hh h0 ⊢
      nlinarith only [h,hh,h0]
  have htriangle (x y z : ℝ) : |x-y-z|≤|x|+|y|+|z| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  by_cases hsmall : w≤small
  · have hx : ‖e‖/ell≤1 := by unfold w at hsmall; rw [add_div] at hsmall; linarith [div_nonneg (norm_nonneg e') hell.le]
    have hx' : ‖e'‖/ell≤1 := by unfold w at hsmall; rw [add_div] at hsmall; linarith [div_nonneg (norm_nonneg e) hell.le]
    have h1 := normalized_error_control ell hell e c R hR hkeep hflag
    have h2 := normalized_error_control ell hell e' c' R' hR' hkeep' hflag'
    rw [min_eq_left hx] at h1
    rw [min_eq_left hx'] at h2
    have hw' : w≤(‖c‖+‖c'‖+R+R')/ell := by unfold w; simp only [add_div];linarith
    have hcost' := small_cost_paid J ell B C₁ hJ hell hB.le hC M hM0 hMup hmono w ‖c‖ ‖c'‖ R R' hw (norm_nonneg _) (norm_nonneg _) hR hR' hw'
    have hdiff (G : Phase →L[ℝ] ℝ) (hG : ‖G‖≤B*J/ell) (x : Phase) (v : Phase × ℝ) (r : ℝ) (hr : 0≤r)
        (hk : v.2=0→‖x-v.1‖≤r) (hf : v.2≠0→ell≤‖v‖) (hx : ‖x‖/ell≤1) :
        |G x-G v.1|≤2*B*M (C₁*‖v‖/ell)+B*(J/ell)*r := by
      rw [← map_sub]
      refine (hnorm G hG (x-v.1)).trans ?_
      by_cases hv : v.2=0
      · have hh := mul_le_mul_of_nonneg_left (hk hv) (show 0≤B*J/ell by positivity)
        have hh' := mul_nonneg (show 0≤2*B by positivity) (hM0 (C₁*‖v‖/ell) (by positivity))
        simp only [div_eq_mul_inv] at hh hh' ⊢
        nlinarith only [hh,hh']
      · have hnv := hf hv
        have hx' := (div_le_one hell).mp hx
        have hnorm' := (norm_sub_le x v.1).trans (add_le_add (hx'.trans hnv) (le_max_left _ _ : ‖v.1‖≤‖v‖))
        change ‖x-v.1‖≤‖v‖+‖v‖ at hnorm'
        have hh := mul_le_mul_of_nonneg_left hnorm' (show 0≤B*J/ell by positivity)
        have hc := mul_le_mul_of_nonneg_left (hcost v hnv) (show 0≤2*B by positivity)
        have h0 : 0≤B*(J/ell)*r := by positivity
        simp only [div_eq_mul_inv] at hh hc h0 ⊢
        nlinarith only [hh,hc,h0]
    have hd1 := hdiff g hg e c R hR hkeep hflag hx
    have hd2 := hdiff g' hg' e' c' R' hR' hkeep' hflag' hx'
    have heq : P'-P-g c.1-g' c'.1 = (P'-P-g e-g' e')+(g e-g c.1)+(g' e'-g' c'.1) := by ring
    rw [heq]
    have hh : |(P'-P-g e-g' e')+(g e-g c.1)+(g' e'-g' c'.1)|≤
        |P'-P-g e-g' e'|+|g e-g c.1|+|g' e'-g' c'.1| :=
      (abs_add_le ((P'-P-g e-g' e')+(g e-g c.1)) (g' e'-g' c'.1)).trans
        (add_le_add (abs_add_le (P'-P-g e-g' e') (g e-g c.1)) le_rfl)
    refine hh.trans ?_
    have hT := hTaylor hsmall
    change |P'-P-g e-g' e'|≤B*M w at hT
    have hM := mul_le_mul_of_nonneg_left hcost' hB.le
    have hcoefF : 3*B≤B' := by unfold B';nlinarith only [hB,hK,sq_nonneg B,mul_nonneg (sq_nonneg (1+B)) hK.le]
    have hcoefA : 4*B^2+B≤B' := by unfold B';nlinarith only [hB,hK,sq_nonneg B,mul_nonneg (sq_nonneg (1+B)) hK.le]
    have hFF := mul_le_mul_of_nonneg_right hcoefF hF
    have hAA := mul_le_mul_of_nonneg_right hcoefA hA
    have hgroup : M (C₁*‖c‖/ell)+M (C₁*‖c'‖/ell)+M' (C₁*‖cb‖/ell)+M' (C₁*‖cb'‖/ell)+(J/ell)*(R+R')+(J'/ell)*(Rb+Rb')=F+H+A+A' := by unfold F H A A';ring
    rw [hgroup]
    have hH' := mul_nonneg hB'.le hH
    have hA'' := mul_nonneg hB'.le hA'
    dsimp only [F,H,A,A'] at hFF hAA hH' hA'' ⊢
    simp only [div_eq_mul_inv] at hT hM hd1 hd2 hFF hAA hH' hA'' ⊢
    nlinarith only [hT,hM,hd1,hd2,hFF,hAA,hH',hA'']
  · let α := small/Λ
    have hα : 0<α := div_pos hs (by linarith)
    have hα1 : α≤1 := (div_le_one (by linarith : 0<Λ)).mpr (hs1.trans hΛ)
    have hKα : 2≤K*α := by
      unfold K α
      have he : (4*Λ/small+4)*(small/Λ)=4+4*(small/Λ) := by field_simp [hs.ne',show Λ≠0 by linarith]
      rw [he];nlinarith only [div_nonneg hs.le (show 0≤Λ by linarith)]
    have hαs : α≤small := div_le_self hs.le hΛ
    have hlarge : α≤w := hαs.trans (le_of_not_ge hsmall)
    have hlarge' : α≤(‖eb‖+‖eb'‖)/ell := by
      have h := (div_le_div_of_nonneg_right hcomp hell.le)
      rw [mul_div_assoc] at h
      have h' := (le_of_not_ge hsmall).trans h
      unfold α
      exact (div_le_iff₀ (by linarith : 0<Λ)).mpr (by simpa [mul_comm] using h')
    have hPay := large_visit_paid J ell α K hJ hell hα hα1 hK hKα M hM0 hMlo
      e e' c c' R R' hR hR' hkeep hflag hkeep' hflag' hlarge
    have hPay' := large_visit_paid J' ell α K hJ' hell hα hα1 hK hKα M' hM0' hMlo'
      eb eb' cb cb' Rb Rb' hRb hRb' hkeepb hflagb hkeepb' hflagb' hlarge'
    change J≤M (C₁*‖c‖/ell)+M (C₁*‖c'‖/ell)+C₁*(J/ell)*(R+R') at hPay
    change J'≤M' (C₁*‖cb‖/ell)+M' (C₁*‖cb'‖/ell)+C₁*(J'/ell)*(Rb+Rb') at hPay'
    have h1 := abs_sub P' P
    have h2 := htriangle (P'-P) (g c.1) (g' c'.1)
    have hL1 := hlin g hg c
    have hL2 := hlin g' hg' c'
    have hP0 := mul_le_mul_of_nonneg_left hPay (show 0≤3*B by positivity)
    have hP1 := mul_le_mul_of_nonneg_left hPay' hB.le
    have hcoefF : 4*B≤B' := by unfold B';nlinarith only [hB,hK,sq_nonneg B,mul_nonneg (sq_nonneg (1+B)) hK.le]
    have hcoefA : 6*B*K≤B' := by
      unfold B'
      nlinarith only [hB,hK,sq_nonneg B,mul_nonneg (sq_nonneg B) hK.le,mul_nonneg hB.le hK.le]
    have hFF := mul_le_mul_of_nonneg_right hcoefF hF
    have hHH := mul_le_mul_of_nonneg_right (show B≤B' by linarith) hH
    have hAA := mul_le_mul_of_nonneg_right hcoefA hA
    have hAA' := mul_le_mul_of_nonneg_right (show 2*B*K≤B' by nlinarith only [hcoefA,mul_nonneg hB.le hK.le]) hA'
    have hgroup : M (C₁*‖c‖/ell)+M (C₁*‖c'‖/ell)+M' (C₁*‖cb‖/ell)+M' (C₁*‖cb'‖/ell)+(J/ell)*(R+R')+(J'/ell)*(Rb+Rb')=F+H+A+A' := by unfold F H A A';ring
    rw [hgroup]
    dsimp only [F,H,A,A'] at hFF hHH hAA hAA'
    unfold F H A A'
    simp only [div_eq_mul_inv] at hP0 hP1 hFF hHH hAA hAA' hL1 hL2 ⊢
    unfold C₁ at hP0 hP1 hFF hHH hL1 hL2 ⊢
    nlinarith only [h1,h2,hP,hP',hL1,hL2,hP0,hP1,hFF,hHH,hAA,hAA']

end RepulsiveChaos.RestartRest
