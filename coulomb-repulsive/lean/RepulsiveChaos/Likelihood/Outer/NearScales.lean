module
public import RepulsiveChaos.Likelihood.Outer.ChainProof

/-! Explicit strict power gaps for A06; the fixed logarithmic powers can
subsequently be absorbed by S3. -/

@[expose] public section
namespace RepulsiveChaos

theorem outer_a06_scales (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    {N : ℕ} (hN : 2 ≤ N) :
    let p := likelihoodScale δ N
    let q := charge N
    let τ := avgTau δ N
    let R := radiusR δ N
    let ε := coreRadius δ N
    let y := (scatterS δ N)^2
    let M := coreM δ N
    (1 ≤ p) ∧ (1 ≤ p*M) ∧ (y ≤ τ) ∧ (1 ≤ (N:ℝ)*y) ∧
    (p^2*M ≤ (N:ℝ)*y) ∧ (p*q*τ ≤ τ^2*R^2) ∧
    ((N:ℝ)*y = 1/ε) ∧
    (Real.sqrt (p*q*τ^3/R^2) ≤ p*ε*(N:ℝ)^(-δ/4)) ∧
    (p*q*τ/R^2 ≤ p*ε*(N:ℝ)^(-δ/4)) ∧
    (τ^2/R^2 ≤ p*(N:ℝ)^(-δ/4)) ∧ (1 ≤ p*(N:ℝ)^(-δ/4)) := by
  dsimp only
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0:ℝ)<N := zero_lt_one.trans_le hn1
  let e : ℝ → ℝ := fun r => (N:ℝ)^r
  have heMul (a b : ℝ) : e a * e b = e (a+b) := (Real.rpow_add hn a b).symm
  have heDiv (a b : ℝ) : e a / e b = e (a-b) := (Real.rpow_sub hn a b).symm
  have heSq (a : ℝ) : e a ^ 2 = e (a*2) := by
    unfold e; rw [← Real.rpow_natCast ((N:ℝ)^a) 2,← Real.rpow_mul hn.le]; norm_num
  have heCube (a : ℝ) : e a ^ 3 = e (a*3) := by
    unfold e; rw [← Real.rpow_natCast ((N:ℝ)^a) 3,← Real.rpow_mul hn.le]; norm_num
  have heSqrt (a : ℝ) : Real.sqrt (e a) = e (a/2) := by
    unfold e; rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]; congr 1; ring
  have heLe {a b : ℝ} (hab : a ≤ b) : e a ≤ e b :=
    Real.rpow_le_rpow_of_exponent_le hn1 hab
  have hep : likelihoodScale δ N = e (1/6-δ/8) := rfl
  have heq : charge N = e (-1) := by unfold charge e; rw [Real.rpow_neg_one]
  have heτ : avgTau δ N = e (-1/6+δ/6) := rfl
  have heR : radiusR δ N = e (-1/6-δ/4) := rfl
  have heε : coreRadius δ N = e (-2/3+δ) := rfl
  have heM : coreM δ N = e (1/3-2*δ) := by
    unfold coreM
    rw [heq,heε,heSq,heDiv]
    congr 1; ring
  have hey : (scatterS δ N)^2 = e (-1/3-δ) := by
    unfold scatterS
    have hh : 0 ≤ charge N / coreRadius δ N := div_nonneg (inv_nonneg.mpr hn.le) (Real.rpow_nonneg hn.le _)
    rw [Real.sq_sqrt hh,heq,heε,heDiv]
    congr 1; ring
  have he1 : (1:ℝ) = e 0 := by simp [e]
  have heN : (N:ℝ) = e 1 := by simp [e]
  have heInv : 1/coreRadius δ N = e (2/3-δ) := by
    rw [he1,heε,heDiv]; congr 1; ring
  rw [heInv,hep,heq,heτ,heR,heε,hey,heM]
  have hgo :
      (e 0 ≤ e (1/6-δ/8)) ∧ (e 0 ≤ e (1/6-δ/8)*e (1/3-2*δ)) ∧
      (e (-1/3-δ) ≤ e (-1/6+δ/6)) ∧ (e 0 ≤ e 1*e (-1/3-δ)) ∧
      (e (1/6-δ/8)^2*e (1/3-2*δ) ≤ e 1*e (-1/3-δ)) ∧
      (e (1/6-δ/8)*e (-1)*e (-1/6+δ/6) ≤ e (-1/6+δ/6)^2*e (-1/6-δ/4)^2) ∧
      (e 1*e (-1/3-δ) = e (2/3-δ)) ∧
      (Real.sqrt (e (1/6-δ/8)*e (-1)*e (-1/6+δ/6)^3/e (-1/6-δ/4)^2) ≤
        e (1/6-δ/8)*e (-2/3+δ)*e (-δ/4)) ∧
      (e (1/6-δ/8)*e (-1)*e (-1/6+δ/6)/e (-1/6-δ/4)^2 ≤
        e (1/6-δ/8)*e (-2/3+δ)*e (-δ/4)) ∧
      (e (-1/6+δ/6)^2/e (-1/6-δ/4)^2 ≤ e (1/6-δ/8)*e (-δ/4)) ∧
      (e 0 ≤ e (1/6-δ/8)*e (-δ/4)) := by
    simp only [heSq,heCube,heMul,heDiv,heSqrt]
    refine ⟨heLe (by linarith),heLe (by linarith),heLe (by linarith),
      heLe (by linarith),heLe (by linarith),heLe (by linarith),?_,
      ?_,?_,?_,?_⟩
    · congr 1; ring
    · apply heLe; linarith
    · apply heLe; linarith
    · apply heLe; linarith
    · apply heLe; linarith
  simpa only [show e 0 = 1 from he1.symm,show e 1 = (N:ℝ) from heN.symm] using hgo

end RepulsiveChaos
