module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.JointPicardReg
public import RieszChaos.ProofsB.InfoData.PerturbJointTransportQuant

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset CoulombCutoff
open scoped ContDiff
namespace VariantJointPicard
variable {J ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s)

theorem abs_sign_rep (t : ℝ) : ∃ σ : ℝ,|σ|=1 ∧ σ*|t|=t := by
  by_cases ht : 0 ≤ t
  · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg ht]⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_neg (lt_of_not_ge ht)]; ring⟩

theorem path_bound_clamp (n j : ℕ) (a : ℝ → ℝ) (h : P.PathBound n j a) (t : ℝ)
    (q : ParameterSpace ell×Phase) (hq : q.1 ∈ s) :
    ‖iteratedFDeriv ℝ j (P.path n 0 (clampLE T t)) q‖ ≤ a |clampLE T t| := by
  obtain ⟨σ,hσ,he⟩ := abs_sign_rep (clampLE T t)
  have ht := P.clamp_abs_mem t
  simpa only [mul_zero,he] using h _ ht σ hσ 0 ⟨le_rfl,ht.1⟩ q hq

/-- The uniform geometric bracket comparison gives a fixed transport
constant for all ranks and all parameters. -/
theorem transport_first (hT : 0 ≤ T) (hR : 0 ≤ R) (hJ : 1 ≤ J) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s) n (a : ℝ → ℝ),P.PathReg n 1 → P.PathBound n 1 a → 
      P.DensityBound (n+1) 1 (fun t=>B^10*A*a t) := by
  obtain ⟨B,hB,hbr⟩ := w1_uniform_inverse_bracket hT hR
  refine ⟨B,by linarith,?_⟩
  intro ell s P n a hreg hbound t q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  let Ψ := P.path n 0 (clampLE T t)
  have hmap := P.path_maps n 0 (clampLE T t)
  have hcomp (x : ParameterSpace ell×Phase) (hx : x.1 ∈ s) :
      japaneseBracket x.2 ≤ B*japaneseBracket (Ψ x).2 :=
    hbr (variantRieszField P.alpha P.rho P.cutoff (P.f n x.1)) (P.φ n x.1)
      (fun r _ y=>P.amplitude n x.1 hx r y) (P.flow n x.1 hx)
      _ (P.clamp_mem t) x.2
  have H := w1_joint_transport_first s P.s_open P.datum Ψ
    (P.datum_reg.of_le (by exact_mod_cast hJ)) (hreg.2.2.1 t) hmap P.A_nonneg (by linarith)
    (fun x hx=>P.datum_bound 1 hJ x ⟨hx,mem_univ _⟩) hcomp q hq
  have he : EqOn (P.density (n+1) t) (P.datum ∘ Ψ) U := fun x hx=>P.next n x.1 hx.1 t x.2
  have hq' : q ∈ U := ⟨hq,mem_univ _⟩
  rw [←iteratedFDerivWithin_of_isOpen 1 hU hq',iteratedFDerivWithin_congr he hq',iteratedFDerivWithin_of_isOpen 1 hU hq']
  exact H.trans (mul_le_mul_of_nonneg_left (P.path_bound_clamp n 1 a hbound t q hq)
    (mul_nonneg (pow_nonneg (by linarith) _) P.A_nonneg))

/-- Higher-order weighted transport step, linear in the highest
path derivative and with fixed lower derivative bound D. -/
theorem transport_top (hT : 0 ≤ T) (hR : 0 ≤ R) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ J) (D : ℝ) (hD : 1 ≤ D) (hAD : A ≤ D) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s) n (a : ℝ → ℝ),P.PathReg n k → 
      (∀ j : ℕ,1 ≤ j → j<k → P.PathBound n j (fun _=>D)) → P.PathBound n k a → 
      P.DensityBound (n+1) k (fun t=> B^10*((Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1))*(1+a t+A)) := by
  obtain ⟨B,hB,hbr⟩ := w1_uniform_inverse_bracket hT hR
  refine ⟨B,by linarith,?_⟩
  intro ell s P n a hreg hlo hbound t q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  let Ψ := P.path n 0 (clampLE T t)
  have hmap := P.path_maps n 0 (clampLE T t)
  have hcomp (x : ParameterSpace ell×Phase) (hx : x.1 ∈ s) :
      japaneseBracket x.2 ≤ B*japaneseBracket (Ψ x).2 :=
    hbr (variantRieszField P.alpha P.rho P.cutoff (P.f n x.1)) (P.φ n x.1)
      (fun r _ y=>P.amplitude n x.1 hx r y) (P.flow n x.1 hx)
      _ (P.clamp_mem t) x.2
  have H := w1_joint_transport_top k hk s P.s_open P.datum Ψ
    (P.datum_reg.of_le (by exact_mod_cast hk4)) (hreg.2.2.1 t) hmap P.A_nonneg hD hAD (by linarith)
    (fun j hj x hx=>P.datum_bound j (hj.trans hk4) x ⟨hx,mem_univ _⟩)
    (fun x hx j hj hjk=>P.path_bound_clamp n j (fun _=>D) (hlo j hj hjk) t x hx) hcomp q hq
  have he : EqOn (P.density (n+1) t) (P.datum ∘ Ψ) U := fun x hx=>P.next n x.1 hx.1 t x.2
  have hq' : q ∈ U := ⟨hq,mem_univ _⟩
  rw [←iteratedFDerivWithin_of_isOpen k hU hq',iteratedFDerivWithin_congr he hq',iteratedFDerivWithin_of_isOpen k hU hq']
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add (add_le_add le_rfl (P.path_bound_clamp n k a hbound t q hq)) le_rfl

end VariantJointPicard
end RieszChaos.ProofsB
