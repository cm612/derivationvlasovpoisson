module
public import RieszChaos.Proofs.PosteriorRates

@[expose] public section
namespace RieszChaos.Proofs
open Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator

theorem cube_distance_le_dim {ell : ℕ} (o x : Euc ell) (d : ℝ) (hd : 0≤d) (hx : x∈cube o d) :
    ‖x-o‖≤(ell:ℝ)*d := by
  have h := coord_norm_sq (x-o) d hd (fun i => hx i)
  by_cases h0 : ell=0
  · subst ell
    simp at h ⊢
    simp [h]
  · have h1 : (1:ℝ)≤ell := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
    have hd' : 0≤(ell:ℝ)*d := by positivity
    have hb : (ell:ℝ)*d^2≤((ell:ℝ)*d)^2 := by nlinarith [mul_nonneg (show 0≤(ell:ℝ)*((ell:ℝ)-1) by positivity) (sq_nonneg d)]
    nlinarith [h.trans hb, norm_nonneg (x-o)]

theorem fisher_var_eventually (C Cstar : ℝ) (hC : 0<C) (hCs : 0<Cstar) :
    ∀ᶠ n : ℝ in atTop,
      ∀ (m ell : ℕ) (a : ℝ) (ha : 0<a) (g : ParameterSpace ell→Phase→ℝ),
      (m:ℝ)≤n^((1:ℝ)/10000) → (ell:ℝ)≤C*(m:ℝ)^6 →
      (∀ x∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g x)) →
      paramLogDerivativeBound g a m Cstar → fisherEntryIntegrable g a →
      ∀ o x : Euc ell, o∈doubledParameterBox a ell → x∈doubledParameterBox a ell →
        x∈cube o (pr_d n) →
        n*‖fisherMatrix g a o-fisherMatrix g a x‖≤pr_K n*(ell:ℝ)^2*pr_d n := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventual_power_dom (C^2*Cstar) (-(438:ℝ)/1000) 0 (by norm_num),
    eventual_power_dom (C*(2*Cstar^2+Cstar^3*Real.exp 1)) ((1031:ℝ)/1000) ((105:ℝ)/100) (by norm_num)] with n hn hsmall hlarge
  have hn0 : 0<n := by linarith
  intro m ell a ha g hm hell hp hder hFI o x ho hx hcube
  obtain ⟨hm9,hm18,hm27,hm48,hL⟩ := posterior_m_ell_bounds n m ell C hn (by positivity) hC.le hm hell
  let A := Cstar*(m:ℝ)^9
  let B := Cstar*(m:ℝ)^18
  let L := (ell:ℝ)*A*‖x-o‖
  let J := (ell:ℝ)*B*‖x-o‖
  let d := pr_d n
  have hd : 0≤d := by dsimp [d,pr_d]; positivity
  have hdist := cube_distance_le_dim o x d hd hcube
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hLL : L≤1 := by
    calc
      _ ≤ (C*n^((1:ℝ)/1000))*(Cstar*n^((1:ℝ)/100))*(C*n^((1:ℝ)/1000)*d) := by
        dsimp [L,A]
        gcongr
        exact hdist.trans (by gcongr)
      _ = (C^2*Cstar)*n^(-(438:ℝ)/1000) := by
        dsimp [d,pr_d]
        have he : n^((1:ℝ)/1000)*n^((1:ℝ)/100)*n^((1:ℝ)/1000)*n^(-(45:ℝ)/100)=n^(-(438:ℝ)/1000) := by
          rw [←Real.rpow_add hn0,←Real.rpow_add hn0,←Real.rpow_add hn0]
          congr 1; norm_num
        rw [←he]; ring
      _ ≤ _ := by simpa using hsmall
  have hJ : J≤(ell:ℝ)^2*B*d := by
    calc
      _ ≤ (ell:ℝ)*B*((ell:ℝ)*d) := by dsimp [J]; gcongr
      _ = _ := by ring
  have hL' : L≤(ell:ℝ)^2*A*d := by
    calc
      _ ≤ (ell:ℝ)*A*((ell:ℝ)*d) := by dsimp [L]; gcongr
      _ = _ := by ring
  have hFD := fisher_matrix_difference g a Cstar m ha hCs hp hder hFI o x ho hx
  change ‖fisherMatrix g a x-fisherMatrix g a o‖≤(ell:ℝ)*(2*A*J+A^2*Real.exp L*L) at hFD
  rw [norm_sub_rev] at hFD
  have hcoef : n*(ell:ℝ)*(2*A*B+A^3*Real.exp 1)≤pr_K n := by
    have hAB : A*B≤Cstar^2*n^((3:ℝ)/100) := by
      dsimp [A,B]
      calc
        _ ≤ Cstar*n^((1:ℝ)/100)*(Cstar*n^((1:ℝ)/100)) := by gcongr
        _ = Cstar^2*(n^((1:ℝ)/100)*n^((1:ℝ)/100)) := by ring
        _ ≤ _ := by
          rw [←Real.rpow_add hn0]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/100+1/100≤3/100)) (by positivity)
    have hA3 : A^3≤Cstar^3*n^((3:ℝ)/100) := by
      calc
        _ ≤ (Cstar*n^((1:ℝ)/100))^3 := by dsimp [A]; gcongr
        _ = _ := by rw [mul_pow,←Real.rpow_natCast (n^((1:ℝ)/100)) 3,←Real.rpow_mul hn0.le]; congr 2 <;> norm_num
    calc
      _ ≤ n*(C*n^((1:ℝ)/1000))*(2*(Cstar^2*n^((3:ℝ)/100))+(Cstar^3*n^((3:ℝ)/100))*Real.exp 1) := by
        have h1 : n*(ell:ℝ)≤n*(C*n^((1:ℝ)/1000)) := mul_le_mul_of_nonneg_left hL hn0.le
        have h2 : 2*A*B+A^3*Real.exp 1≤2*(Cstar^2*n^((3:ℝ)/100))+(Cstar^3*n^((3:ℝ)/100))*Real.exp 1 := by
          rw [mul_assoc 2 A B]
          exact add_le_add (mul_le_mul_of_nonneg_left hAB (by norm_num)) (mul_le_mul_of_nonneg_right hA3 (by positivity))
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C*(2*Cstar^2+Cstar^3*Real.exp 1)*n^((1031:ℝ)/1000) := by
        have he : n*n^((1:ℝ)/1000)*n^((3:ℝ)/100)=n^((1031:ℝ)/1000) := by
          calc
            _ = n^(1:ℝ)*n^((1:ℝ)/1000)*n^((3:ℝ)/100) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add hn0,←Real.rpow_add hn0]; congr 1; norm_num
        rw [←he]; ring
      _ ≤ _ := hlarge
  calc
    _ ≤ n*((ell:ℝ)*(2*A*J+A^2*Real.exp L*L)) := by gcongr
    _ ≤ n*((ell:ℝ)*(2*A*((ell:ℝ)^2*B*d)+A^2*Real.exp 1*((ell:ℝ)^2*A*d))) := by
      gcongr
    _ = (n*(ell:ℝ)*(2*A*B+A^3*Real.exp 1))*(ell:ℝ)^2*d := by ring
    _ ≤ _ := by gcongr

end RieszChaos.Proofs
