module
public import ChaosF.Section4.Proofs.PairDifference
public import ChaosF.Section4.Proofs.PointwiseScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Price algebra used in S:internal: the factor u² costs only
four powers of the logarithm, so the exterior term is absorbed
into A_* with the same b_e²/u_e scale. -/
theorem pointwise_near_price_algebra (N : ℕ) (hN : 2≤N) (r u a : ℝ)
    (hr : 0<r) (hu : 0<u) (ha : 0≤a)
    (hNear : u≤2*logScale N^2) (B : ℝ) (k : ℕ) (hB : 0≤B)
    (ha' : a≤B*logScale N^k*S4.aOne N) :
    let b := charge N/(r*u)
    b*(scH N^2*a/r+b/u)≤(4*B+1)*logScale N^(k+4)*(S4.aStep N*b^2/u) := by
  intro b
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  have hb : 0≤b := by unfold b; positivity
  have hL : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9,show (2:ℝ)≤N by exact_mod_cast hN]
  have hL0 : 0≤logScale N := zero_le_one.trans hL
  have hLk : 1≤logScale N^(k+4) := one_le_pow₀ hL
  have hU : u^2≤4*logScale N^4 := by nlinarith [pow_le_pow_left₀ hu.le hNear 2]
  have hA : 0≤S4.aOne N := by unfold S4.aOne a0 scD scH scd scds powScale likelihoodScale; positivity
  have hAs : 1≤S4.aStep N := by unfold S4.aStep; exact le_add_of_nonneg_right (mul_nonneg (by positivity) hA)
  have hqN : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have he : b*(scH N^2*a/r+b/u)=((N:ℝ)*scH N^2*a*u^2+1)*(b^2/u) := by
    unfold b charge; field_simp <;> ring
  rw [he]
  have haa : (N:ℝ)*scH N^2*a*u^2≤4*B*logScale N^(k+4)*((N:ℝ)*scH N^2*S4.aOne N) := by
    calc
      _ ≤ (N:ℝ)*scH N^2*(B*logScale N^k*S4.aOne N)*(4*logScale N^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha' (by positivity)) hU (sq_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hh : (N:ℝ)*scH N^2*S4.aOne N≤S4.aStep N := by unfold S4.aStep; linarith
  have hcoeff : (N:ℝ)*scH N^2*a*u^2+1≤(4*B+1)*logScale N^(k+4)*S4.aStep N := by
    have he := mul_le_mul_of_nonneg_left hh (show 0≤4*B*logScale N^(k+4) by positivity)
    have h1 := mul_le_mul hLk hAs (by norm_num : (0:ℝ)≤1) (by positivity : 0≤logScale N^(k+4))
    nlinarith only [haa,he,h1]
  exact (mul_le_mul_of_nonneg_right hcoeff (div_nonneg (sq_nonneg _) hu.le)).trans_eq (by ring)

/-- A near price speed has the expected logarithmic cap, uniformly
in the individual reference marks. -/
theorem pointwise_price_speed {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.Inner)
    (E : Env) (back : Bool) (x y : Phase) (hx : ‖x.2‖≤logScale N^2) (hy : ‖y.2‖≤logScale N^2)
    (hnear : I.near E back x y) :
    I.pu E back x y≤2*logScale N^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  have hL : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9,show (2:ℝ)≤N by exact_mod_cast hN]
  have hd : dPlus I.h N≤I.h := by
    rw [hI.1]
    unfold dPlus scH powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hn,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  unfold Step.pu
  refine max_le (by linarith [norm_sub_le x.2 y.2]) ?_
  have hr : I.pr E back x y≤I.h := hnear.trans hd
  have he := (div_le_one hh).2 hr
  exact he.trans (by nlinarith)

/-- Turn the quantitative relative bound, together with the
simultaneous half-bound, into the desired per-edge cost. -/
theorem pointwise_near_from_ratio {N : ℕ} (hN : 2≤N) {I : Step N} (hI : I.Inner)
    {E : Env} {Z : ℝ→Config N} (back : Bool) (i j : Fin N) (S₀ : Finset (Fin N))
    (a B Cr Cp : ℝ) (k m : ℕ) (ha : 0≤a) (hB : 0≤B) (hCr : 0<Cr) (hCp : 0<Cp)
    (ha' : a≤B*logScale N^k*S4.aOne N)
    (r u b : ℝ) (hr : 0<r) (hu : 0<u) (hb : b=charge N/(r*u)) (hU : u≤2*logScale N^2)
    (K : Pos→Pos)
    (hPair : ∀ Δ : ℝ,0≤Δ → Δ≤1/2 →
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) →
      I.fdiff E Z K back i j≤Cp*(b*Δ))
    (hHalf : ∀ t∈Icc I.a I.b, ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤(1/2)*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖)
    (W : ℝ) (hW : 0≤W)
    (hRatio : ∀ t∈Icc I.a I.b, ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
      Cr*logScale N^m*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖*(I.h^2*a/r+b/u+W)) :
    I.fdiff E Z K back i j≤Cp*Cr*(4*B+1)*logScale N^(m+k+4)*(S4.aStep N*b^2/u+b*W) := by
  have hb0 : 0≤b := by rw [hb]; unfold charge; positivity
  have hL : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9,show (2:ℝ)≤N by exact_mod_cast hN]
  have hΛ : 0≤Cr*logScale N^m := by positivity [show 0≤logScale N by linarith]
  let R := Cr*logScale N^m*(I.h^2*a/r+b/u+W)
  have hR : 0≤R := by unfold R; positivity
  let Δ := min (1/2) R
  have hΔ : 0≤Δ := le_min (by norm_num) hR
  have hΔ1 : Δ≤1/2 := min_le_left _ _
  have hΔR : Δ≤R := min_le_right _ _
  have hDisp (t : ℝ) (ht : t∈Icc I.a I.b) : ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
      Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖ := by
    rw [min_mul_of_nonneg _ _ (show 0≤max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖ from (norm_nonneg _).trans (le_max_right _ _))]
    refine le_min (hHalf t ht) ?_
    exact (hRatio t ht).trans_eq (by unfold R; ring)
  have he := hPair Δ hΔ hΔ1 hDisp
  have hAs : 0≤S4.aStep N := by unfold S4.aStep S4.aOne a0 scD scH scd scds powScale likelihoodScale charge; positivity
  have hB' : 1≤(4*B+1)*logScale N^(k+4) := by
    have he := mul_le_mul (show 1≤4*B+1 by linarith) (one_le_pow₀ hL (n:=k+4)) (by norm_num : (0:ℝ)≤1) (by positivity : 0≤4*B+1)
    simpa only [one_mul,mul_one] using he
  have he' := pointwise_near_price_algebra N hN r u a hr hu ha hU B k hB ha'
  rw [←hb,←hI.1] at he'
  calc
    _ ≤ Cp*(b*R) := he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔR hb0) hCp.le)
    _ = Cp*(Cr*logScale N^m)*(b*(I.h^2*a/r+b/u)+b*W) := by unfold R; ring
    _ ≤ Cp*(Cr*logScale N^m)*((4*B+1)*logScale N^(k+4)*(S4.aStep N*b^2/u)+(4*B+1)*logScale N^(k+4)*(b*W)) :=
      mul_le_mul_of_nonneg_left (add_le_add he' (le_mul_of_one_le_left (mul_nonneg hb0 hW) hB')) (by positivity)
    _ = _ := by rw [show m+k+4=m+(k+4) by omega,pow_add]; ring

end ChaosF.Proofs
