module
public import RieszChaos.ProofsB.InfoData.VariantEncounterAggregate
public import RieszChaos.ProofsB.InfoData.VariantRetainedGeometricScales

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

/-- The actual separated-scale matrix estimates imply logarithmic
information even at zero cutoff or the Coulomb endpoint. The logarithmic
rate is chosen before the frequency-dependent upper radius and grid
threshold. -/
theorem w1_variant_retained_frobenius (b B c₀ : ℝ) (hb : 0 < b) (hB : 0 < B) (hc₀ : 0 < c₀) :
    ∃ d : ℝ,0 < d ∧
      ∀ (Cmesh Ccut Rmax : ℝ),0 < Cmesh → 0 < Ccut → 0 < Rmax → ∀ (α ρ : ℕ → ℝ) (m : ℕ → ℕ),
      (∀ N ≥ 2,1 < α N ∧ α N ≤ 2) → (∀ N ≥ 2,0 ≤ ρ N ∧ ρ N ≤ (N:ℝ)^(-b)) → (∀ N ≥ 2,2-α N ≤ B/Real.log (N:ℝ)) → (∀ᶠ N : ℕ in atTop,c₀*Real.log (N:ℝ) ≤ Real.log (m N:ℝ)) → ∀ᶠ N : ℕ in atTop,
      ∀ (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (J : Phase → Phase → ℝ)
      (C : Finset Phase) (U : ℝ → Set (Phase×Phase)) (c L t : ℝ),0 ≤ c → 0 ≤ t → (∀ r,0 < r → r ≤ Rmax → Cmesh*Real.exp (-Real.log (m N:ℝ)) ≤ r → Ccut*ρ N ≤ r → c*(L^2*t*r^(4-2*α N)) ≤ ∑ q ∈ tbCountSet C (U r) (m N),(w1_variantEntry f J (m N) q.1 q.2)^2) → (∀ r,0 < r → r ≤ Rmax → Cmesh*Real.exp (-Real.log (m N:ℝ)) ≤ r → Ccut*ρ N ≤ r → ∀ p ∈ U r,∃ σ ∈ Icc 0 t,∀ q : Phase×Phase,
          dist p.1 q.1 ≤ 1/(m N:ℝ) → dist p.2 q.2 ≤ 1/(m N:ℝ) → (∀ s ∈ Icc 0 t,(r+|s-σ|)/4 ≤ ‖(Φ s 0 q.1).1-(Φ s 0 q.2).1‖) ∧
          ‖(Φ σ 0 q.1).1-(Φ σ 0 q.2).1‖ ≤ 2*r) → c*d*L^2*t*Real.log (N:ℝ) ≤ ∑ a ∈ C,∑ b ∈ C,(w1_variantEntry f J (m N) a b)^2 := by
  obtain ⟨d,hd,H⟩ := w1_variant_retained_geometric_scales 16 b B c₀ (by norm_num) hb hB hc₀
  refine ⟨d*Real.exp (-2),mul_pos hd (Real.exp_pos _),?_⟩
  intro Cmesh Ccut Rmax hm hcut hR α ρ m hα hρ hexp hlog
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  obtain ⟨j₀,hj₀⟩ := exists_nat_ge (-Real.log Rmax/Real.log 16)
  have hRad (j : ℕ) (hj : j₀ ≤ j) : Real.exp (-(j:ℝ)*Real.log 16) ≤ Rmax := by
    rw [←Real.exp_log hR]
    apply Real.exp_le_exp.mpr
    have H := (div_le_iff₀ hlog16).mp hj₀
    have H' := mul_le_mul_of_nonneg_right (show (j₀:ℝ) ≤ j by exact_mod_cast hj) hlog16.le
    linarith
  filter_upwards [H Cmesh Ccut hm hcut α ρ (fun N=>Real.log (m N:ℝ)) hα hρ hexp hlog j₀] with N hN
  obtain ⟨J₀,hJ₀,hcard,hscales⟩ := hN
  intro f Φ J C U c L t hc ht hscale hgeom
  let S := Finset.Icc j₀ J₀
  have hsum : (d*Real.exp (-2))*L^2*t*Real.log (N:ℝ) ≤ ∑ j ∈ S,L^2*t*(Real.exp (-(j:ℝ)*Real.log 16))^(4-2*α N) := by
    have hcard' : d*Real.log (N:ℝ) ≤ (S.card:ℝ) := by
      dsimp only [S]; rw [Nat.card_Icc]; convert hcard using 2 <;> omega
    calc
      _=(d*Real.log (N:ℝ))*(L^2*t*Real.exp (-2)) := by ring
      _ ≤ (S.card:ℝ)*(L^2*t*Real.exp (-2)) := mul_le_mul_of_nonneg_right hcard' (by positivity)
      _=∑ j ∈ S,L^2*t*Real.exp (-2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (hscales j hj).2.2.2 (mul_nonneg (sq_nonneg _) ht)
  have H' := w1_variant_encounter_aggregate Φ J C (m N) S (α N) t L c hc U
    (fun j hj=>hscale _ (Real.exp_pos _) (hRad j (Finset.mem_Icc.mp hj).1)
      (hscales j hj).1 (hscales j hj).2.1)
    (fun j hj=>hgeom _ (Real.exp_pos _) (hRad j (Finset.mem_Icc.mp hj).1)
      (hscales j hj).1 (hscales j hj).2.1)
  convert (mul_le_mul_of_nonneg_left hsum hc).trans H' using 1 <;> ring

end RieszChaos.ProofsB
