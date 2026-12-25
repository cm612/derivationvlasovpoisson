module
public import RieszChaos.ProofsB.InfoData.PerturbTimedCompositionJet
public import RieszChaos.ProofsB.InfoData.PerturbUniformBracket

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

/-- Uniform all-time transport of the derivative ladder and its weighted
bounds. Constants are explicit in the initial weight and path bounds. -/
theorem w1_variant_transport_jets (M : ℕ) (g : Phase→ℝ) (hreg : ContDiff ℝ M g)
    (ψ : ℝ→Phase→Phase) (hψ : ∀ t,ContDiff ℝ M (ψ t))
    (hc : ∀ j≤M,Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (ψ p.1) p.2))
    (D B : ℝ) (hD : 1≤D) (hB : 1≤B)
    (hb : ∀ j : ℕ,1≤j→j≤M→∀ t z,‖iteratedFDeriv ℝ j (ψ t) z‖≤D^j)
    (hcmp : ∀ t z,japaneseBracket z≤B*japaneseBracket (ψ t z)) :
    (∀ t,ContDiff ℝ M (g ∘ ψ t)) ∧
    (∀ j≤M,Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (g ∘ ψ p.1) p.2)) ∧
    ∀ j≤M,∀ k : ℕ,∀ A : ℝ,0≤A→
      (∀ i≤j,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ i g z‖≤A)→
      ∀ t z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (g ∘ ψ t) z‖≤B^k*((j.factorial:ℝ)*A*D^j) := by
  refine ⟨fun t=>hreg.comp (hψ t),?_,?_⟩
  · intro j hj
    have H := w1_timed_comp_jet M (univ : Set Phase) (univ : Set Phase) isOpen_univ isOpen_univ
      ψ (fun _=>g) (fun _=>mapsTo_univ _ _) (fun t=>(hψ t).contDiffOn) (fun _=>hreg.contDiffOn)
      (fun i hi=>(hc i hi).continuousOn)
      (fun i hi=>((hreg.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp continuous_snd).continuousOn)
    simpa only [univ_prod_univ,continuousOn_univ] using H.2 j hj
  · intro j hj k A hA hA' t z
    have hcomp := norm_iteratedFDeriv_comp_le hreg (hψ t) (by exact_mod_cast hj) z
      (C:=A/(japaneseBracket (ψ t z))^k) (D:=D)
      (fun i hi=>by
        apply (le_div_iff₀ (pow_pos (japaneseBracket_pos _) k)).2
        rw [mul_comm]; exact hA' i hi _)
      (fun i hi1 hi=>hb i hi1 (hi.trans hj) t z)
    have hW : japaneseBracket z^k≤B^k*(japaneseBracket (ψ t z))^k := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos z).le (hcmp t z) _
    calc
      _≤japaneseBracket z^k*((j.factorial:ℝ)*(A/(japaneseBracket (ψ t z))^k)*D^j) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg (japaneseBracket_pos z).le k)
      _≤B^k*(japaneseBracket (ψ t z))^k*((j.factorial:ℝ)*(A/(japaneseBracket (ψ t z))^k)*D^j) :=
        mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hA (pow_nonneg (japaneseBracket_pos _).le k))) (pow_nonneg (zero_le_one.trans hD) j))
      _=_ := by field_simp [(japaneseBracket_pos (ψ t z)).ne']

end RieszChaos.ProofsB
