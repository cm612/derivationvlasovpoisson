module
public import ChaosF.Section7.Proofs.MatrixLightEvent
public import ChaosF.Section6.Proofs.DyadicRadii

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The fine radius catalogue has logarithmic cardinality and covers
every admissible radius from above within a factor two. -/
theorem matrix_radius_grid (N : ℕ) (hN : 2≤N) (E : Env) (hβ : BetaRange E.β) :
    ∃ R : Finset ℝ,(R.card:ℝ)≤4*logScale N ∧ (∀ y∈R,y∈Icc (E.ε N) (scRho N)) ∧
      ∀ z∈Icc (E.ε N) (scRho N),∃ y∈R,z≤y ∧ y≤2*z := by
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn : 0<(N:ℝ) := zero_lt_one.trans_le hn₁
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hερ : E.ε N≤scRho N := by
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    have := hβ.1
    norm_num [eta]
    linarith
  have hρ1 : scRho N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hL : 1≤logScale N := prc_logScale_ge_one hN
  have hlog : Real.log (scRho N/E.ε N)≤logScale N := by
    rw [Real.log_div hρ.ne' hε.ne']
    change Real.log (scRho N)-Real.log ((N:ℝ)^(-E.β))≤_
    rw [Real.log_rpow hn]
    have hlogN := Real.log_nonneg hn₁
    have hlogρ := Real.log_nonpos hρ.le hρ1
    have hL' : Real.log (N:ℝ)≤logScale N := Real.log_le_log hn (by linarith)
    nlinarith [hβ.2,mul_nonneg hlogN (show 0≤1-E.β by linarith [hβ.2])]
  have hlog2 : Real.logb 2 (scRho N/E.ε N)≤2*logScale N := by
    unfold Real.logb
    have hpos : 0<Real.log 2 := Real.log_pos (by norm_num)
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤Real.log 2 by linarith [Real.log_two_gt_d9]) (show 0≤2*logScale N by positivity)]
  obtain ⟨k,hk,hmin,hcover⟩ := dyadic_radii (E.ε N) (scRho N) hε hερ
  let f (j : ℕ) := min (scRho N) (E.ε N*2^j)
  let R := (Finset.range (k+1)).image f
  refine ⟨R,?_,?_,?_⟩
  · have hR : (R.card:ℝ)≤(k:ℝ)+1 := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _) : R.card≤k+1)
    linarith
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hmin j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1,min_le_left _ _⟩
  · intro z hz
    obtain ⟨j,hj,hl,hu⟩ := hcover z (hε.le.trans hz.1) hz.2
    refine ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,hl,?_⟩
    exact (min_le_right _ _).trans (by simpa only [max_eq_right hz.1] using hu)

/-- Radius enlargement changes only the fine indicator and its explicit
weight; the nonlocal actual predictor and local auxiliary kernel remain
unchanged. -/
theorem matrix_probe_radius_mono {N d : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (κ z y : ℝ) (hκ : 0≤κ) (hz : 0<z) (hzy : z≤y) (hyz : y≤2*z)
    (Q : (Fin (d+2)→Phase)→ℝ) (hQ : ∀ w,0≤Q w)
    (a : Fin (d+2)→Fin N) (Z : Config N) :
    matrixProbeTuple F L back κ z (fun w=>charge N/z^2*Q w) a Z≤
      4*matrixProbeTuple F L back κ y (fun w=>charge N/y^2*Q w) a Z := by
  have hy := hz.trans_le hzy
  have hq : 0≤charge N := by unfold charge; positivity
  have hm : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (a 0) (a 1)→
      Fine F L back Z (ypos F L back Z) κ y (Icc L.I.b L.T') (a 0) (a 1) := by
    rintro ⟨hne,hf,t,ht,hr⟩
    exact ⟨hne,hf,t,ht,hr.trans (mul_le_mul_of_nonneg_left hzy hκ)⟩
  unfold matrixProbeTuple
  by_cases h : Function.Injective a ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (a 0) (a 1)
  swap
  · rw [ite_eq_right h]
    split_ifs
    · positivity [hQ (fun r=>Z (a r))]
    · norm_num
  rw [ite_eq_left h,ite_eq_left ⟨h.1,hm h.2⟩]
  have hcoef : charge N/z^2≤4*(charge N/y^2) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hz) (sq_pos_of_pos hy)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz 2) hq]
  exact (mul_le_mul_of_nonneg_right hcoef (hQ _)).trans_eq (by ring)

end ChaosF.Proofs
