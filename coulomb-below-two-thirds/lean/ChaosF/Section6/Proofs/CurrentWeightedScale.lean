module
public import ChaosF.Section6.Proofs.CurrentSignedScaleCore

@[expose] public section
namespace ChaosF.Proofs

/-- The hatted weighted impulse theorem has the required current-step
scale before the final multiplication by h. Logarithmic enlargement
of the receiver mass is harmless. -/
theorem current_weighted_scale (N : ℕ) (hN : 2≤N) (K A : ℝ) (hK : 1≤K) (hA : 1≤A) :
    let h := scH N
    let r := curSigR N
    let q := charge N
    let p := likelihoodScale N
    let Bq := q/scRf N^2
    let W₀ := K*(N:ℝ)*h
    let B := K*p*Bq
    let t := A*p
    W₀*Real.sqrt (q*h)+Real.sqrt (t*(q*h^2*W₀*(W₀+B/r)))+
      t*(q*h*(W₀+B/r^2))≤(1+Real.sqrt (6*A)+6*A)*K*((N:ℝ)*h*q/r) := by
  intro h r q p Bq W₀ B t
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn₀ _
  have hq : 0<q := inv_pos.mpr hn₀
  have hp : 0<p := Real.rpow_pos_of_pos hn₀ _
  have hB : 0≤Bq := by unfold Bq; positivity
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hA₀ : 0≤A := zero_le_one.trans hA
  obtain ⟨hrEq,_,_,_,_,hlin,hvar⟩ := cur_sig_raw N hN (7/10) (by norm_num [BetaRange])
  have hr : 0<r := by change 0<curSigR N; rw [hrEq]; positivity
  have hr₁ : r≤1 := by change curSigR N≤1; rw [hrEq]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  let X := (N:ℝ)*h*q/r
  have hX : 0≤X := by unfold X; positivity
  have hpplus : p≤frameOmitPPlus h N := by
    unfold frameOmitPPlus frameOmitMuPlus frameOmitHC
    have hx : 0<scD N*scW N^(-(2/3:ℝ)) := by unfold scD scW powScale; positivity
    exact le_mul_of_one_le_right hp.le (by have := div_nonneg hh.le (lt_min hh hx).le; linarith)
  have heq : Real.sqrt (q*h)≤q/r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0≤q*h)]
    have h1 : q*h=(N:ℝ)^(-1.260880:ℝ) := by
      unfold q charge h scH powScale
      rw [←Real.rpow_neg_one,←Real.rpow_add hn₀]
      norm_num [eta]
    have h2 : (q/r)^2=(N:ℝ)^(-1.237880:ℝ) := by
      change ((N:ℝ)⁻¹/curSigR N)^2=_
      rw [hrEq,←Real.rpow_neg_one,←Real.rpow_sub hn₀,←Real.rpow_natCast,←Real.rpow_mul hn₀.le]
      norm_num
    rw [h1,h2]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hfirst : W₀*Real.sqrt (q*h)≤K*X := (mul_le_mul_of_nonneg_left heq (by unfold W₀; positivity)).trans_eq (by unfold X W₀; ring)
  have hlin' : p*q*h*((N:ℝ)*h+p*Bq/r^2)≤6*X := by
    calc
      _ ≤ frameOmitPPlus h N*q*h*((N:ℝ)*h+p*Bq/r^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpplus hq.le) hh.le) (by positivity)
      _ ≤ 6*(N:ℝ)^(-0.395536:ℝ)*X := hlin
      _ ≤ 6*X := by
        have h := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num : (-0.395536:ℝ)≤0)
        nlinarith only [mul_le_mul_of_nonneg_right h hX]
  have hvar' : p*q*h^2*((N:ℝ)*h)*((N:ℝ)*h+p*Bq/r^2)≤6*X^2 := by
    calc
      _ ≤ frameOmitPPlus h N*q*h^2*((N:ℝ)*h)*((N:ℝ)*h+p*Bq/r^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpplus hq.le) (sq_nonneg h)) (by positivity)) (by positivity)
      _ ≤ 6*(N:ℝ)^(-0.037476:ℝ)*X^2 := hvar
      _ ≤ 6*X^2 := by
        have h := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num : (-0.037476:ℝ)≤0)
        nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg X)]
  have hlin'' : t*(q*h*(W₀+B/r^2))≤6*A*K*X := by
    calc
      _ = A*K*(p*q*h*((N:ℝ)*h+p*Bq/r^2)) := by unfold t W₀ B; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlin' (mul_nonneg hA₀ hK₀)).trans_eq (by ring)
  have hR2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le]
  have hdiv : B/r≤B/r^2 := div_le_div_of_nonneg_left (by unfold B; positivity) (sq_pos_of_pos hr) hR2
  have hvar'' : t*(q*h^2*W₀*(W₀+B/r))≤(6*A)*(K*X)^2 := by
    calc
      _ ≤ t*(q*h^2*W₀*(W₀+B/r^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right hdiv W₀)
          (by unfold W₀; positivity : 0≤q*h^2*W₀)) (by unfold t; positivity)
      _ = A*K^2*(p*q*h^2*((N:ℝ)*h)*((N:ℝ)*h+p*Bq/r^2)) := by unfold t W₀ B; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hvar' (show 0≤A*K^2 by positivity)).trans_eq (by ring)
  have hroot : Real.sqrt (t*(q*h^2*W₀*(W₀+B/r)))≤Real.sqrt (6*A)*K*X := by
    exact (Real.sqrt_le_sqrt hvar'').trans_eq (by rw [Real.sqrt_mul (by positivity : 0≤6*A),Real.sqrt_sq (by positivity : 0≤K*X)]; ring)
  linarith only [hfirst,hroot,hlin'',show (1+Real.sqrt (6*A)+6*A)*K*X=K*X+Real.sqrt (6*A)*K*X+6*A*K*X by ring]

end ChaosF.Proofs
