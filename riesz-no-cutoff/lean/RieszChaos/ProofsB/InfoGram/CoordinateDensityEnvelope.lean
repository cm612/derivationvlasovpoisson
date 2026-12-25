module

public import RieszChaos.Proofs.PosteriorFisher

/-! # Exact one-sided density derivatives and a common relative envelope -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set RieszChaos.Proofs

/-- Apply the true log score bounds to a coordinate segment in the
closed cube. All densities and all their segment derivatives have
integrable domination relative to any fixed positive reference slice. -/
theorem infoGram_coordinate_density_envelope {ell : ℕ} {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (g : Euc ell→ℝ) (hpos : ∀ x∈cube 0 d,0 < g x)
    (hreg : ContDiffOn ℝ 3 (fun y=>Real.log (g y)) (cube 0 d))
    (hscore : ∀ x∈cube 0 d,∀ i,|scoreCoord (cube 0 d) (fun y=>Real.log (g y)) x i| ≤ B)
    (x : Euc ell) (hx : x∈cube 0 d) (i : Fin ell) :
    let η := coordLine x d i
    let Q (s : ℝ) := 2*d*scoreCoord (cube 0 d) (fun y=>Real.log (g y)) (η s) i
    (∀ s∈Icc (0:ℝ) 1,HasDerivWithinAt (fun t=>g (η t)) (g (η s)*Q s) (Icc 0 1) s) ∧
    ∀ a∈Icc (0:ℝ) 1,∀ s∈Icc (0:ℝ) 1,
      |Real.log (g (η s))-Real.log (g (η a))| ≤ (2*d*B)*|s-a| ∧
      g (η s) ≤ Real.exp (2*d*B)*g (η a) ∧
      |g (η s)*Q s| ≤ ((2*d*B)*Real.exp (2*d*B))*g (η a) := by
  intro η Q
  have hη (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : η s∈cube 0 d := coordLine_mem x d hd hx i s hs
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t=>Real.log (g (η t))) (Q s) (Icc 0 1) s :=
    coordLine_score_derivative d hd x hx i _ hreg s hs
  have hQ (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : |Q s| ≤ 2*d*B := by
    dsimp only [Q]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d)]
    exact mul_le_mul_of_nonneg_left (hscore _ (hη s hs) i) (by positivity)
  refine ⟨?_,?_⟩
  · intro s hs
    have H := (hD s hs).exp
    rw [Real.exp_log (hpos _ (hη s hs))] at H
    exact H.congr_of_mem (fun y hy=>(Real.exp_log (hpos _ (hη y hy))).symm) hs
  · intro a ha s hs
    have hlog := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hD
      (fun s hs=>by simpa only [Real.norm_eq_abs] using hQ s hs) ha hs
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hlog
    refine ⟨hlog,?_ ,?_⟩
    · have hDiff : |s-a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2,hs.1],by linarith [ha.1,hs.2]⟩
      have h' := hlog.trans (mul_le_of_le_one_right (show 0 ≤ 2*d*B by positivity) hDiff)
      rw [← Real.exp_log (hpos _ (hη s hs)),← Real.exp_log (hpos _ (hη a ha)),← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log (g (η s))-Real.log (g (η a)))])
    · have hDiff : |s-a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2,hs.1],by linarith [ha.1,hs.2]⟩
      have h' := hlog.trans (mul_le_of_le_one_right (show 0 ≤ 2*d*B by positivity) hDiff)
      have hg : g (η s) ≤ Real.exp (2*d*B)*g (η a) := by
        rw [← Real.exp_log (hpos _ (hη s hs)),← Real.exp_log (hpos _ (hη a ha)),← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log (g (η s))-Real.log (g (η a)))])
      rw [abs_mul,abs_of_pos (hpos _ (hη s hs))]
      exact (mul_le_mul hg (hQ s hs) (abs_nonneg _) (by positivity [hpos _ (hη a ha)])).trans_eq (by ring)

end RieszChaos.ProofsB
