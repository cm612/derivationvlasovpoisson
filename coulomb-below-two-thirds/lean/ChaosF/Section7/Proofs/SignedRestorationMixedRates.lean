module
public import ChaosF.Section7.Proofs.SignedRepeatSquareRates

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs
open scoped ENNReal

/-- All mixed cross-tree terms share one monomial. In the exterior tree
only the overlapping part of a full edge adds a term containing the cap. -/
theorem signed_restoration_edge_products (D q τ R p h : ℝ)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hτ : 0 ≤ τ) (hR : 0 ≤ R) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (J H V U Z : ℝ≥0∞)
    (hJ : J ≤ ENNReal.ofReal (D*τ*R^2)) (hH : H ≤ ENNReal.ofReal (D*q*τ^2))
    (hV : V ≤ ENNReal.ofReal (D*q*R^2)) (hU : U ≤ ENNReal.ofReal (D*q^2*τ))
    (hZ : Z ≤ ENNReal.ofReal (D*(q^2*τ+p*q*τ*h))) :
    max (J*H*V) (J*J*U) ≤ ENNReal.ofReal (D^3*q^2*τ^3*R^4) ∧
    max (J*H*H*V) (max (J*J*H*U) (J*J*H*Z)) ≤
      ENNReal.ofReal (D^4*(q^3*τ^5*R^4+p*q^2*τ^5*R^4*h)) := by
  have hExtra : 0 ≤ p*q^2*τ^5*R^4*h := by positivity
  have hAdd := ENNReal.ofReal_le_ofReal (show D^4*(q^3*τ^5*R^4) ≤
      D^4*(q^3*τ^5*R^4+p*q^2*τ^5*R^4*h) from
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hExtra) (by positivity))
  constructor
  · apply max_le
    · refine (mul_le_mul' (mul_le_mul' hJ hH) hV).trans_eq ?_
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · refine (mul_le_mul' (mul_le_mul' hJ hJ) hU).trans_eq ?_
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  · apply max_le
    · refine ((mul_le_mul' (mul_le_mul' (mul_le_mul' hJ hH) hH) hV).trans_eq ?_).trans hAdd
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · apply max_le
      · refine ((mul_le_mul' (mul_le_mul' (mul_le_mul' hJ hJ) hH) hU).trans_eq ?_).trans hAdd
        rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      · refine (mul_le_mul' (mul_le_mul' (mul_le_mul' hJ hJ) hH) hZ).trans_eq ?_
        rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The two polynomial margins pay for the ordinary mixed rates and the
additional overlap cost of the full restoration edge, respectively. -/
theorem signed_restoration_raw_scales {N : ℕ} (L : Restart N) (hOuter : L.Outer) (hN : 2 ≤ N) :
    let q := charge N
    let τ := scTau N
    let R := scRf N
    let Bp := q/R^2
    let Wc := (N:ℝ)*τ^3*ff N
    let We := (N:ℝ)*τ^5*ff N
    Bp*((N:ℝ)^4*(q^2*τ^3*R^4)) ≤ Wc*L.sq ∧
    Bp*((N:ℝ)^5*(q^3*τ^5*R^4+T0 L*q^2*τ^5*R^4*L.I.h)) ≤ 2*We*L.sq := by
  dsimp only
  let x : ℝ := N
  let q := charge N
  let τ := scTau N
  let R := scRf N
  let Bp := q/R^2
  let Wc := x*τ^3*ff N
  let We := x*τ^5*ff N
  have hN₁ : 1 ≤ N := by omega
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN₁
  have hq : 0 < q := by unfold q charge; positivity
  obtain ⟨hR,_,hτ,_,_,_,hNq,_,_,_,_,_,_⟩ := coarse_scale_bounds N hN
  have hNq' : x*q=1 := hNq
  have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  have hA : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hh)
  have hg : 0 < gg N := by unfold gg charge scTau scRf powScale; positivity
  have hgg : gg N ≤ 1 := by
    have hx₀ : 0 < x := by linarith
    unfold gg charge scTau scRf powScale
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀,←Real.rpow_sub hx₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num [eta])
  have hΓ : 1 ≤ scGam N := Real.one_le_rpow hx (by norm_num [eta])
  have hdec := Real.rpow_le_one_of_one_le_of_nonpos hx (show (-0.01:ℝ) ≤ 0 by norm_num)
  have hRates := signed_impulse_rate_margins L hOuter hN₁
  have hq' : q ≤ τ*L.sq := by
    calc
      _ ≤ scGam N*q := le_mul_of_one_le_left hq.le hΓ
      _ ≤ τ*gg N*L.sq := ((div_le_iff₀ (by positivity : 0 < τ*gg N*L.sq)).mp
        (hRates.2.2.2.2.trans hdec)).trans_eq (one_mul _)
      _ ≤ τ*L.sq := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hτ.le hgg) hA.le
  have hp' : T0 L*L.I.h ≤ τ*L.sq := by
    have hγh : scGam N*L.I.h ≤ τ :=
      ((div_le_iff₀ hτ).mp (hRates.2.2.2.1.trans hdec)).trans_eq (one_mul _)
    unfold T0
    calc
      _ = (scGam N*L.I.h)*L.sq := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hγh hA.le
  have hR₀ : R ≠ 0 := hR.ne'
  change Bp*(x^4*(q^2*τ^3*R^4)) ≤ Wc*L.sq ∧
    Bp*(x^5*(q^3*τ^5*R^4+T0 L*q^2*τ^5*R^4*L.I.h)) ≤ 2*We*L.sq
  have hxq : x^2*q=x := by
    calc
      _ = x*(x*q) := by ring
      _ = _ := by rw [hNq',mul_one]
  constructor
  · calc
      _ = (x*τ^3*R^2)*(x*q)^3 := by unfold Bp; field_simp [hR₀] <;> ring
      _ = (x^2*τ^3*R^2)*q := by
        rw [hNq',one_pow,mul_one]
        calc _ = (x^2*q)*τ^3*R^2 := by rw [hxq]
             _ = _ := by ring
      _ ≤ (x^2*τ^3*R^2)*(τ*L.sq) := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = _ := by unfold Wc ff x τ R; ring
  · calc
      _ = (x*τ^5*R^2)*(x*q)^4+(x^2*τ^5*R^2)*(T0 L*L.I.h)*(x*q)^3 := by
        unfold Bp
        field_simp [hR₀] <;> ring
      _ = (x^2*τ^5*R^2)*q+(x^2*τ^5*R^2)*(T0 L*L.I.h) := by
        simp only [hNq',one_pow,mul_one]
        have h' : (x^2*τ^5*R^2)*q=x*τ^5*R^2 := by
          calc _ = (x^2*q)*τ^5*R^2 := by ring
               _ = _ := by rw [hxq]
        rw [h']
      _ ≤ (x^2*τ^5*R^2)*(τ*L.sq)+(x^2*τ^5*R^2)*(τ*L.sq) :=
        add_le_add (mul_le_mul_of_nonneg_left hq' (by positivity))
          (mul_le_mul_of_nonneg_left hp' (by positivity))
      _ = _ := by unfold We ff x τ R; ring

end ChaosF.S7
