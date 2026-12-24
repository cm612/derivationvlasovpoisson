module
public import ChaosF.Section4.Proofs.PointwisePairCosts

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Continuity of both kernels at the origin and everywhere else. -/
theorem pointwise_K_cont {N : ℕ} (E : Env) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hζ : Cutoff E.ζ) (hε : 0<E.ε N) (K : Pos→Pos) (hK : K∈({E.K N,nearK E χ N}:Set (Pos→Pos))) :
    Continuous K := by
  have hc := pointwise_core_cont hζ hε
  rcases hK with h|h
  · subst K; exact hc
  · have h' : K=nearK E χ N := by simpa using h
    subst K; unfold nearK radialForce
    exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hc

/-- If the two positions are at least ε, both full and truncated
force secants are dominated by the full Coulomb force secant. -/
theorem pointwise_K_far_factor {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ,1≤C ∧ ∀ N : ℕ,∀ E : Env, Cutoff E.ζ → 0<E.ε N → 0<scTau N →
      ∀ x y : Pos,E.ε N≤‖x‖ → E.ε N≤‖y‖ → ∀ K∈({E.K N,nearK E χ N}:Set (Pos→Pos)),
        ‖K x-K y‖≤C*‖E.K N x-E.K N y‖ := by
  obtain ⟨C,hC,h⟩ := pointwise_radial_force_difference hχ
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro N E hζ hε hR x y hx hy K hK
  rcases hK with hh|hh
  · subst K
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  · have he : K=nearK E χ N := by simpa using hh
    subst K
    exact (h E.ζ hζ (E.ε N) (scTau N) hε hR x y hx hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Compare a fixed good target to all sources outside the frozen
S₀, preserving exactly its missed-source cost. -/
theorem pointwise_miss_cost {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (hd : 0<I.d) (hε : 0<E.ε N) (hed : E.ε N≤I.d/4)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Z : ℝ→Config N) (hZ : E.Solution Z)
    (S₀ : Finset (Fin N)) (δ Λ : ℝ) (m₁ : ℕ) (hList : I.IsContactList E Z δ Λ m₁ S₀)
    (back : Bool) (i : Fin N) (hi : i∈S₀) (K : Pos→Pos) (hK : K∈({E.K N,nearK E χ N}:Set (Pos→Pos)))
    (C : ℝ) (hC : 0≤C) (hFactor : ∀ x y : Pos,E.ε N≤‖x‖ → E.ε N≤‖y‖ →
        ‖K x-K y‖≤C*‖E.K N x-E.K N y‖) :
    ∑ j∈S₀ᶜ.erase i,I.fdiff E Z K back i j≤C*I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i := by
  unfold Step.miss
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j∉S₀ := mem_compl.mp (mem_erase.mp hj).2
  obtain ⟨hiC,hriC⟩ := pointwise_mark_cont hE I ht Z hZ back i
  obtain ⟨hjC,hrjC⟩ := pointwise_mark_cont hE I ht Z hZ back j
  have hKc := pointwise_K_cont E χ hχ hE.cut hε K hK
  let F := fun t=>charge N*‖K ((Z t i).1-(Z t j).1)-K ((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let G := fun t=>charge N*‖Kout ((Z t i).1-(Z t j).1)-Kout ((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖
  have hcF : ContinuousOn F (Icc I.a I.b) := continuousOn_const.mul (((hKc.comp_continuousOn (hiC.fst.sub hjC.fst)).sub (hKc.comp_continuousOn (hriC.fst.sub hrjC.fst))).norm)
  have hKout : Continuous Kout := by
    unfold Kout outForce radialForce
    have hc := pointwise_core_cont hE.cut hε
    exact hc.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const (I.d/4))).smul hc)
  have hcG : ContinuousOn G (Icc I.a I.b) := continuousOn_const.mul (((hKout.comp_continuousOn (hiC.fst.sub hjC.fst)).sub (hKout.comp_continuousOn (hriC.fst.sub hrjC.fst))).norm)
  change (∫ t in I.a..I.b,F t)≤C*(∫ t in I.a..I.b,G t)
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht.order (hcF.intervalIntegrable_of_Icc ht.order) ((hcG.const_mul C).intervalIntegrable_of_Icc ht.order)
  intro t ht'
  obtain ⟨hx,hy,hx',hy'⟩ := pointwise_omitted_pair hE I ht hd hε hed χ hχ Z hZ S₀ δ Λ m₁ hList back i j hi hj' t ht'
  unfold F G Kout
  rw [hx',hy']
  have hf := hFactor ((Z t i).1-(Z t j).1) ((I.ref E Z back t i).1-(I.ref E Z back t j).1)
    (by linarith) (by linarith)
  exact (mul_le_mul_of_nonneg_left hf (by unfold charge; positivity)).trans_eq (by ring)

/-- All pairs outside the near graph but inside the source list cost
the matrix term with h²(s_i+s_j). -/
theorem pointwise_far_cost {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d) (hε : 0<E.ε N) (hed : E.ε N≤I.d/4)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Z : ℝ→Config N) (hZ : E.Solution Z)
    (S₀ : Finset (Fin N)) (δ Λ : ℝ) (m₁ : ℕ) (hList : I.IsContactList E Z δ Λ m₁ S₀)
    (hδ : δ≤I.d/8) (hdnear : I.d≤dPlus I.h N)
    (back : Bool) (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀)
    (hfar : ¬I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (s : Fin N→ℝ) (hs : ∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖≤s i)
    (K : Pos→Pos) (hK : K∈({E.K N,nearK E χ N}:Set (Pos→Pos)))
    (C : ℝ) (hC : 0≤C) (hFactor : ∀ x y : Pos,E.ε N≤‖x‖ → E.ε N≤‖y‖ →
        ‖K x-K y‖≤C*‖E.K N x-E.K N y‖) :
    I.fdiff E Z K back i j≤32*C*I.h^2*I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)*(s i+s j) := by
  have hKc := pointwise_K_cont E χ hχ hE.cut hε K hK
  have he := pointwise_integral_secant hE I ht hh hd Z hZ back i j K hKc (32*C*I.h*(s i+s j))
  refine (he ?_).trans_eq (by ring)
  intro t ht'
  let x := (Z t i).1-(Z t j).1
  let y := (I.ref E Z back t i).1-(I.ref E Z back t j).1
  have hr : I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)≤max (E.ε N) ‖y‖ := by
    apply csInf_le
    · exact ⟨E.ε N,fun a ha=>by obtain ⟨u,hu,rfl⟩ := ha; exact le_max_left _ _⟩
    · exact ⟨t,ht',rfl⟩
  have hy : I.d≤‖y‖ := by
    have hfar' := lt_of_not_ge hfar
    change dPlus I.h N<I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) at hfar'
    have he := hdnear.trans (hfar'.le.trans hr)
    exact (le_max_iff.mp he).resolve_left (by linarith)
  have hdxy : ‖x-y‖≤I.d/4 := (pointwise_relative_move (E:=E) I Z back t i j).trans
    ((add_le_add (hList.error i hi t ht' back) (hList.error j hj t ht' back)).trans (by linarith))
  have hxy' : ‖x-y‖≤I.h*(s i+s j) := (pointwise_relative_move (E:=E) I Z back t i j).trans
    ((add_le_add (pointwise_dev_position I hh Z back t i (s i) (hs i hi t ht')) (pointwise_dev_position I hh Z back t j (s j) (hs j hj t ht'))).trans_eq (by ring))
  have hx : E.ε N≤‖x‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
  have hf := hFactor x y hx (by linarith)
  have hg := pointwise_far_secant hE.cut hε hd hed x y hy hdxy
  refine hf.trans ((mul_le_mul_of_nonneg_left hg hC).trans ?_)
  have hhh := mul_le_mul_of_nonneg_left hxy' (show 0≤32*C*((max I.d ‖y‖)^3)⁻¹ by positivity)
  change C*(32*((max I.d ‖y‖)^3)⁻¹*‖x-y‖)≤32*C*I.h*(s i+s j)*((max I.d ‖y‖)^3)⁻¹
  convert hhh using 1 <;> ring

end ChaosF.Proofs
