module
public import ChaosF.Section5.Proofs.FuturePriceScales

@[expose] public section
namespace ChaosF.Proofs

/-- A dyadic upper radius above a positive mark in a fixed interval.
The factor two bounds all inverse powers of the frozen price in
terms of the bin endpoint. -/
theorem future_upper_bin (b U v : ℝ) (hb : 0<b) (hv : b≤v) (hvU : v≤U)
    (K : ℕ) (hK : U/b<(2:ℝ)^K) : ∃ k<K,
      v≤2*b*(2:ℝ)^k ∧ 2*b*(2:ℝ)^k≤2*v := by
  have h : 1≤v/b := (le_div_iff₀ hb).2 (by simpa using hv)
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
  have hk : k<K := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    (hlo.trans_lt ((div_le_div_of_nonneg_right hvU hb.le).trans_lt hK))
  have h₁ := (div_lt_iff₀ hb).mp hhi
  have h₂ := (le_div_iff₀ hb).mp hlo
  rw [pow_succ] at h₁
  exact ⟨k,hk,by nlinarith only [h₁],by nlinarith only [h₂]⟩

/-- A single finite family of price bins covers all near edges. It
has O(L²) entries; all valid bin speed caps are O(L²). -/
theorem future_price_bin_family (N : ℕ) (hN : 2≤N) :
    ∃ K : ℕ,1≤K ∧ (K:ℝ)≤35*logScale N^2 ∧
      ∀ v : ℝ,(N:ℝ)⁻¹≤v → v≤4*logScale N^2 →
        ∃ k<K,v≤2*(N:ℝ)⁻¹*(2:ℝ)^k ∧ 2*(N:ℝ)⁻¹*(2:ℝ)^k≤2*v := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL := mid_logScale_one_le N hN
  let b := (N:ℝ)⁻¹
  let U := 4*logScale N^2
  have hb : 0<b := inv_pos.mpr hn
  have hU : 1≤U := by unfold U; nlinarith
  have hb1 : b≤1 := inv_le_one_of_one_le₀ hn1
  have hratio : 0<b/U := div_pos hb (zero_lt_one.trans_le hU)
  have hratio1 : b/U≤1 := (div_le_one (zero_lt_one.trans_le hU)).2 (hb1.trans hU)
  obtain ⟨K,hK1,hK,_,hKl⟩ := future_matrix_dyadic (b/U) hratio hratio1
  have hlogb : |Real.log b|≤logScale N := by
    unfold b; rw [Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg hn1)]
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_le_log hn; linarith
  have hlogU : |Real.log U|≤U := by
    rw [abs_of_nonneg (Real.log_nonneg hU)]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hU)]
  have hlog : |Real.log (b/U)|≤logScale N+U := by
    rw [Real.log_div hb.ne' (zero_lt_one.trans_le hU).ne']
    exact (abs_sub _ _).trans (add_le_add hlogb hlogU)
  have hK' : U/b<(2:ℝ)^K := by
    have he : 2/(b/U)=2*(U/b) := by field_simp
    have hh : 0<U/b := div_pos (zero_lt_one.trans_le hU) hb
    exact (show U/b<2/(b/U) by rw [he]; linarith).trans_le hK
  refine ⟨K,hK1,?_,?_⟩
  · have h := hKl.trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (by norm_num : (0:ℝ)≤5))
    have hsq : logScale N≤logScale N^2 := by nlinarith
    unfold U at h
    nlinarith only [h,hsq,hL,show 1≤logScale N^2 by nlinarith]
  · intro v hv hvU
    exact future_upper_bin b U v hb hv hvU K hK'

/-- The actual price weights are pointwise dominated by a fixed
bin coefficient (with a universal factor 32). -/
theorem future_price_weight_bin (q A h y u z v Y U Z V : ℝ)
    (hq : 0≤q) (hA : 0≤A) (hh : 0≤h)
    (hy : 0<y) (hu : 0<u) (hz : 0<z) (hv : 0<v)
    (hY : y≤Y ∧ Y≤2*y) (hU : u≤U ∧ U≤2*u)
    (hZ : z≤Z ∧ Z≤2*z) (hV : v≤V ∧ V≤2*v) :
    A*(q/(y*u))^2/u≤32*A*q^2/(Y^2*U^3) ∧
    h*(q/(y*u))*(q/(z*v))/y≤32*h*q^2/(Y^2*U*Z*V) := by
  have hY0 : 0<Y := hy.trans_le hY.1
  have hU0 : 0<U := hu.trans_le hU.1
  have hZ0 : 0<Z := hz.trans_le hZ.1
  have hV0 : 0<V := hv.trans_le hV.1
  have h₁ : Y^2*U^3≤32*(y^2*u^3) := by
    calc
      _ ≤ (2*y)^2*(2*u)^3 := by gcongr <;> linarith [hY.2,hU.2,hZ.2,hV.2]
      _ = _ := by ring
  have h₂ : Y^2*U*Z*V≤32*(y^2*u*z*v) := by
    calc
      _ ≤ (2*y)^2*(2*u)*(2*z)*(2*v) := by gcongr <;> linarith [hY.2,hU.2,hZ.2,hV.2]
      _ = _ := by ring
  constructor
  · have he : A*(q/(y*u))^2/u=A*q^2/(y^2*u^3) := by field_simp
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₁ (show 0≤A*q^2 by positivity)).trans_eq (by ring)
  · have he : h*(q/(y*u))*(q/(z*v))/y=h*q^2/(y^2*u*z*v) := by field_simp
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₂ (show 0≤h*q^2 by positivity)).trans_eq (by ring)

/-- The actual test speed cap is twice the upper dyadic speed. -/
theorem future_price_weight_bin_wide (q A h y u z v Y U Z V : ℝ)
    (hq : 0≤q) (hA : 0≤A) (hh : 0≤h)
    (hy : 0<y) (hu : 0<u) (hz : 0<z) (hv : 0<v)
    (hY : y≤Y ∧ Y≤2*y) (hU : u≤U ∧ U≤4*u)
    (hZ : z≤Z ∧ Z≤2*z) (hV : v≤V ∧ V≤4*v) :
    A*(q/(y*u))^2/u≤256*A*q^2/(Y^2*U^3) ∧
    h*(q/(y*u))*(q/(z*v))/y≤256*h*q^2/(Y^2*U*Z*V) := by
  have hY0 : 0<Y := hy.trans_le hY.1
  have hU0 : 0<U := hu.trans_le hU.1
  have hZ0 : 0<Z := hz.trans_le hZ.1
  have hV0 : 0<V := hv.trans_le hV.1
  have h₁ : Y^2*U^3≤256*(y^2*u^3) := by
    calc
      _ ≤ (2*y)^2*(4*u)^3 := by gcongr <;> linarith [hY.2,hU.2,hZ.2,hV.2]
      _ = _ := by ring
  have h₂ : Y^2*U*Z*V≤256*(y^2*u*z*v) := by
    calc
      _ ≤ (2*y)^2*(4*u)*(2*z)*(4*v) := by gcongr <;> linarith [hY.2,hU.2,hZ.2,hV.2]
      _ ≤ _ := by nlinarith only [show 0≤y^2*u*z*v by positivity]
  constructor
  · have he : A*(q/(y*u))^2/u=A*q^2/(y^2*u^3) := by field_simp
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₁ (show 0≤A*q^2 by positivity)).trans_eq (by ring)
  · have he : h*(q/(y*u))*(q/(z*v))/y=h*q^2/(y^2*u*z*v) := by field_simp
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₂ (show 0≤h*q^2 by positivity)).trans_eq (by ring)
end ChaosF.Proofs
