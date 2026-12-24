module
public import ChaosF.Section5.Proofs.VisitGramOmit

@[expose] public section
namespace ChaosF.Proofs
open CoulombCutoff

/-- The two Gram-moment scales after multiplying by the squared shifted-gradient scale. -/
theorem visit_gram_scale (N : ℕ) (hN : 2≤N) (r v : ℝ) (hr : 0<r)
    (hrt : r≤2*scTau N) (hv : 0<v) (hvt : v≤scTau N) :
    let ρ := scRho N
    let τ := scTau N
    let a := max r ρ
    let ell := min 1 (r/v)
    let m := (N:ℝ)*τ*r^2
    (charge N*r/a^2/ell)^2*(m+m^2) ≤ 4*(charge N/ρ^2*τ^3+τ^4) := by
  dsimp only
  let ρ := scRho N
  let τ := scTau N
  let a := max r ρ
  let q := charge N
  let n : ℝ := N
  let m := n*τ*r^2
  let ell := min 1 (r/v)
  change (q*r/a^2/ell)^2*(m+m^2)≤4*(q/ρ^2*τ^3+τ^4)
  have hn : 0<n := by dsimp [n]; exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hρτ : ρ≤τ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [ρ,τ,scRho,scTau,powScale,eta])
  have ha : 0<a := hr.trans_le (le_max_left _ _)
  have hra : r≤a := le_max_left _ _
  have hρa : ρ≤a := le_max_right _ _
  have hq : q=n⁻¹ := rfl
  have hqpos : 0<q := by rw [hq]; positivity
  have he : 0<ell := lt_min one_pos (div_pos hr hv)
  have h₁ : (q*r/a^2/ell)^2*m=q*τ*r^4/(a^4*ell^2) := by
    rw [hq]; unfold m; field_simp
  have h₂ : (q*r/a^2/ell)^2*m^2=τ^2*r^6/(a^4*ell^2) := by
    rw [hq]; unfold m; field_simp
  rw [mul_add,h₁,h₂]
  by_cases hf : 1≤r/v
  · have hel : ell=1 := min_eq_left hf
    rw [hel,one_pow,mul_one]
    have h₁' : q*τ*r^4/a^4≤q*τ := by
      apply (div_le_iff₀ (by positivity : 0<a^4)).mpr
      gcongr
    have h₂' : τ^2*r^6/a^4≤4*τ^4 := by
      apply (div_le_iff₀ (by positivity : 0<a^4)).mpr
      calc
        _ = τ^2*r^2*r^4 := by ring
        _ ≤ τ^2*(2*τ)^2*a^4 := by gcongr
        _ = _ := by ring
    have h₃ : q*τ≤q/ρ^2*τ^3 := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : 0<ρ^2)).mpr
      calc
        _ ≤ q*τ*τ^2 := by gcongr
        _ = _ := by ring
    have hnon : 0≤q/ρ^2*τ^3 := by positivity
    linarith
  · have hel : ell=r/v := min_eq_right (le_of_not_ge hf)
    have heq₁ : q*τ*r^4/(a^4*ell^2)=q*τ*r^2*v^2/a^4 := by rw [hel]; field_simp
    have heq₂ : τ^2*r^6/(a^4*ell^2)=τ^2*r^4*v^2/a^4 := by rw [hel]; field_simp
    rw [heq₁,heq₂]
    have h₁' : q*τ*r^2*v^2/a^4≤q/ρ^2*τ^3 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (by positivity : 0<a^4) (by positivity : 0<ρ^2)).mpr
      calc
        _ = q*τ*v^2*(r^2*ρ^2) := by ring
        _ ≤ q*τ*τ^2*(a^2*a^2) := by gcongr
        _ = _ := by ring
    have h₂' : τ^2*r^4*v^2/a^4≤τ^4 := by
      apply (div_le_iff₀ (by positivity : 0<a^4)).mpr
      calc
        _ = τ^2*v^2*r^4 := by ring
        _ ≤ τ^2*τ^2*a^4 := by gcongr
        _ = _ := by ring
    have hnon : 0≤q/ρ^2*τ^3 := by positivity
    linarith [show 0≤τ^4 by positivity]
end ChaosF.Proofs
