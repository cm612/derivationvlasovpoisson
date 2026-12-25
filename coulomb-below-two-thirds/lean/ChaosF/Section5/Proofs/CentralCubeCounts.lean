module
public import ChaosF.Section5.Proofs.CentralCubeFamilyCost

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_cube_count_caps {N : ℕ} (hN : 2≤N) (K y B n : ℝ)
    (hK : 0≤K) (hy : scH N≤y) (hB : aTh N≤B)
    (hcount : n≤K*(likelihoodScale N/(N*y*B^2)+likelihoodScale N/(N*y^2*B))) :
    n≤2*K*likelihoodScale N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have ha : 0<aTh N := (Real.rpow_pos_of_pos hn _).trans_le (central_cube_basic_powers N hN).1
  have hy0 := hh.le.trans hy
  have hB0 := ha.le.trans hB
  obtain ⟨_,h₁,h₂,_⟩ := light_scales N hN
  have h₁' : 1≤(N:ℝ)*y*B^2 := (Real.one_le_rpow hn1 (by norm_num [eta])).trans
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hy hn.le) (pow_le_pow_left₀ ha.le hB 2) (sq_nonneg _) (by positivity)))
  have h₂' : 1≤(N:ℝ)*y^2*B := (Real.one_le_rpow hn1 (by norm_num [eta])).trans
    (h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hy 2) hn.le) hB ha.le (by positivity)))
  have hs₁ : likelihoodScale N/(N*y*B^2)≤likelihoodScale N :=
    div_le_self hp.le h₁'
  have hs₂ : likelihoodScale N/(N*y^2*B)≤likelihoodScale N :=
    div_le_self hp.le h₂'
  exact hcount.trans ((mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) hK).trans_eq (by ring))

theorem central_cube_near_incidence {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (K K₀ n : ℝ) (hK : 1≤K) (hK₀ : 0≤K₀) (hK₀K : K₀≤K)
    (hn : 0≤n) (hcount : n≤K₀*likelihoodScale N) :
    K*(likelihoodScale N*(1+Q.m N)+N*(n*(K₀*scH N)^3)*Q.m N)≤
      K^5*likelihoodScale N*(1+gStar N*Q.m N) := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hN' _
  have hh : 0<scH N := Real.rpow_pos_of_pos hN' _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hN' _).trans_le hQ.low
  have hK0 := zero_le_one.trans hK
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hK4 : 1≤K^4 := one_le_pow₀ hK
  have hV : n*(K₀*scH N)^3≤K^4*likelihoodScale N*scH N^3 := by
    calc
      _ ≤ (K*likelihoodScale N)*(K*scH N)^3 :=
        mul_le_mul (hcount.trans (mul_le_mul_of_nonneg_right hK₀K hp.le))
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hK₀K hh.le) 3)
          (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ K*(K^4*(likelihoodScale N*(1+Q.m N))+N*(K^4*likelihoodScale N*scH N^3)*Q.m N) := by
      apply mul_le_mul_of_nonneg_left _ hK0
      exact add_le_add (le_mul_of_one_le_left (by positivity) hK4)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hN'.le) hm)
    _ = _ := by unfold gStar; ring

end ChaosF.Proofs
