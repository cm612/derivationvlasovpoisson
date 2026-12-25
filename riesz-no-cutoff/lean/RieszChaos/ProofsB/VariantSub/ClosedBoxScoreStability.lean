module

public import RieszChaos.ProofsB.InfoGram.ClosedBoxScoreContinuity

/-! # Stability of the score on the entire closed parameter cube -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set RieszChaos.Proofs

set_option maxHeartbeats 900000 in
theorem variant_closed_box_score_stability {ell : ℕ} {d H : ℝ} (hd : 0<d) (hH : 0 ≤ H)
    (f g : Euc ell  →  ℝ)
    (hf : ContDiffOn ℝ 3 f (cube 0 d)) (hg : ContDiffOn ℝ 3 g (cube 0 d))
    (hF : ∀ y ∈ cube 0 d,∀ i j,|hessCoord (cube 0 d) f y i j| ≤ H)
    (hG : ∀ y ∈ cube 0 d,∀ i j,|hessCoord (cube 0 d) g y i j| ≤ H)
    {η : Euc ell} (hη : η ∈ cube 0 d) (i : Fin ell)
    {r e : ℝ} (hr : 0<r) (hr₁ : r ≤ 1) (he : 0 ≤ e)
    (hDiff : ∀ y ∈ cube 0 d,|f y-g y| ≤ e) :
    |scoreCoord (cube 0 d) f η i-scoreCoord (cube 0 d) g η i| ≤ 
      2*e/(d*r)+4*d*(ell:ℝ)*H*r := by
  let t₀ := (η i+d)/(2*d)
  let u := if t₀ ≤ (1:ℝ)/2 then (1:ℝ) else 0
  let clock (s : ℝ) := (1-s)*t₀+s*u
  let P (s : ℝ) := coordLine η d i (clock s)
  let C := 2*d*(u-t₀)
  have h₀ : t₀ ∈ Icc (0:ℝ) 1 := coordLine_t_mem η d hd hη i
  have hu : u ∈ Icc (0:ℝ) 1 := by dsimp [u]; split <;> norm_num
  have hC₁ : d ≤ |C| := by
    rw [show C=(2*d)*(u-t₀) from rfl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d)]
    have hh : (1:ℝ)/2 ≤ |u-t₀| := by
      dsimp [u]
      split
      · rw [abs_of_nonneg (by linarith [h₀.2])]; linarith
      · rw [zero_sub,abs_neg,abs_of_nonneg h₀.1]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hh hd.le]
  have hC₂ : |C| ≤ 2*d := by
    rw [show C=(2*d)*(u-t₀) from rfl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d)]
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by linarith [hu.1,h₀.2],by linarith [hu.2,h₀.1]⟩)
  have hCp : 0 < |C| := hd.trans_le hC₁
  have hClock (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : clock s ∈ Icc (0:ℝ) 1 :=
    (convex_Icc (0:ℝ) 1) h₀ hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hP (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : P s ∈ cube 0 d :=
    coordLine_mem η d hd hη i _ (hClock s hs)
  have hp₀ : P 0=η := by simpa [P,clock,t₀] using coordLine_at η d hd i
  have hPdiff (s : ℝ) : P s-η=(C*s) • (EuclideanSpace.single i (1:ℝ) : Euc ell) := by
    have ht : -d+2*d*t₀-η i=0 := by dsimp [t₀]; field_simp [hd.ne']; ring
    unfold P coordLine
    rw [add_sub_cancel_left]
    congr 1
    dsimp only [clock,C]
    linarith only [ht]
  let score (h : Euc ell → ℝ) (s : ℝ) := scoreCoord (cube 0 d) h (P s) i
  let q (s : ℝ) := f (P s)-g (P s)-s*(C*(score f 0-score g 0))
  have hDer (v : Euc ell → ℝ) (hv : ContDiffOn ℝ 3 v (cube 0 d)) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t=>v (P t)) (C*score v s) (Icc 0 1) s := by
    have H₀ : HasDerivAt clock (u-t₀) s := by
      have hh := (((hasDerivAt_id s).const_mul (u-t₀)).const_add t₀)
      convert hh using 1
      · funext v
        dsimp [clock]; ring
      · ring
    have H' := (coordLine_score_derivative d hd η hη i v hv
      (clock s) (hClock s hs)).scomp s H₀.hasDerivWithinAt hClock
    convert H' using 1
    · rfl
    · dsimp [C,score,P]; ring
  have hLip (v : Euc ell → ℝ) (hv : ContDiffOn ℝ 3 v (cube 0 d))
      (hess : ∀ y ∈ cube 0 d,∀ i j,|hessCoord (cube 0 d) v y i j| ≤ H)
      (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) :
      |score v s-score v 0| ≤ ((ell:ℝ)*H*|C|)*r := by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans hr₁⟩
    have H' := score_coordinate_lipschitz (cube 0 d) (cube_convex 0 _)
      (cube_uniqueDiff 0 _ hd) v hv H hH hess η (P s) hη (hP s hs') i
    rw [hPdiff,norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ s from hs.1)] at H'
    change |scoreCoord (cube 0 d) v (P s) i-scoreCoord (cube 0 d) v (P 0) i| ≤ _
    rw [hp₀]
    have hc : 0 ≤ (ell:ℝ)*H*|C| := by positivity
    have hb := mul_le_mul_of_nonneg_left hs.2 hc
    exact H'.trans (by nlinarith)
  have hDq (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) :
      HasDerivWithinAt q ((C*score f s-C*score g s)-C*(score f 0-score g 0)) (Icc 0 r) s :=
    (((hDer f hf s ⟨hs.1,hs.2.trans hr₁⟩).sub (hDer g hg s ⟨hs.1,hs.2.trans hr₁⟩)).sub
      ((hasDerivWithinAt_id s (Icc (0:ℝ) 1)).mul_const _)).mono (Icc_subset_Icc_right hr₁) |>.congr_deriv (by simp)
  have hq' (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) :
      ‖(C*score f s-C*score g s)-C*(score f 0-score g 0)‖ ≤ |C| *(2*((ell:ℝ)*H*|C|)*r) := by
    rw [Real.norm_eq_abs,show C*score f s-C*score g s-C*(score f 0-score g 0)=
      C*((score f s-score f 0)-(score g s-score g 0)) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hLip f hf hF s hs,hLip g hg hG s hs])) (abs_nonneg _)
  have hq := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le hDq hq'
    ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩
  rw [sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hr.le] at hq
  have hval : |r*(C*(score f 0-score g 0))| ≤ 2*e+(|C| *(2*((ell:ℝ)*H*|C|)*r))*r := by
    have hq₀ : r*(C*(score f 0-score g 0))=(f (P r)-g (P r))-(f (P 0)-g (P 0))-(q r-q 0) := by
      dsimp [q]; ring
    rw [hq₀]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (by linarith [hDiff _ (hP r ⟨hr.le,hr₁⟩),hDiff _ (hP 0 ⟨le_rfl,zero_le_one⟩)])) hq)
  rw [abs_mul,abs_of_pos hr,abs_mul] at hval
  have hquot : |score f 0-score g 0| ≤ 2*e/(r*|C|)+2*((ell:ℝ)*H*|C|)*r := by
    have hp : 0 < r*|C| := mul_pos hr hCp
    have H' : |score f 0-score g 0| ≤ (2*e+(|C| *(2*((ell:ℝ)*H*|C|)*r))*r)/(r*|C|) :=
      (le_div_iff₀ hp).mpr (by linarith only [hval])
    convert H' using 1
    field_simp [hr.ne',hCp.ne']
  calc
    _ = |score f 0-score g 0| := by simp [score,hp₀]
    _  ≤  _ := hquot
    _  ≤  _ := by
      refine add_le_add ?_ ?_
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hC₁ hr.le)
      · nlinarith [mul_le_mul_of_nonneg_left hC₂ (show 0 ≤ 2*(ell:ℝ)*H*r by positivity)]

end RieszChaos.ProofsB
