module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.UniformZeroBound
public import RieszChaos.ProofsB.VariantSub.JointPicardPathBounds
public import RieszChaos.ProofsB.VariantSub.PicardTransportStep
public import RieszChaos.ProofsB.VariantSub.PicardMajorants

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval
namespace VariantJointPicard

/-- First-order Picard rank induction on the actual rescaled family.
The constants are chosen before dimension, datum, rank and time.
The recurrence is Volterra, not contraction in the first jet norm. -/
theorem uniform_first_rank {J : ℕ} (hJ : 1 ≤ J) {T R K A : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)}
      (P : VariantJointPicard J ell T R K A s) n,
      P.DensityReg n 1 ∧ P.PathReg n 1 ∧
      (∀ j ≤ 1,P.DensityBound n j (fun _=>D)) ∧ P.PathBound n 1 (fun _=>D) := by
  obtain ⟨Z,hZ,hzero⟩ := uniform_zero_bound (K:=K) hT hR hA
  obtain ⟨C,hC,hfield⟩ := field_step (J:=J) 1
  obtain ⟨B,hB,htransport⟩ := transport_first (K:=K) (A:=A) hT hR hJ
  let E := Real.exp ((1+K)*T)
  let U := 1+E*(1+T)
  let V := E*C
  let W := B^10*A
  let A₀ := A+W*U+1
  let K₀ := W*V
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := mul_nonneg hE hC
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg hB _) hA
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hK₀ : 0 ≤ K₀ := mul_nonneg hW hV
  obtain ⟨u,huc,hun,hu0,hus,hub⟩ := w1_picard_primitive_bound hT hA₀ hK₀
  let Q := A₀*Real.exp (2*K₀*T)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hQb (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : u n t ≤ Q :=
    (hub n t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*K₀))) hA₀)
  let D := 1+Z+Q+U+V*T*Q
  have hD : 1 ≤ D := by unfold D; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  refine ⟨D,hD,?_⟩
  intro ell s P
  let b := fun n j t=>if j=0 then Z else u n t
  have hbnon (n j : ℕ) (hj : j ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ b n j t := by
    by_cases he : j=0 <;> simp [b,he,hZ,hun n t ht]
  have Hstep (n : ℕ) (hreg : P.DensityReg n 1) (hb : P.DensityBound n 1 (u n)) :
      P.PathReg n 1 ∧ P.DensityReg (n+1) 1 ∧
      P.PathBound n 1 (fun t=>U+V*∫ r in 0..t,u n r) ∧ P.DensityBound (n+1) 1 (u (n+1)) := by
    have hb0 (j : ℕ) (hj : j ≤ 1) : P.DensityBound n j (b n j) := by
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · simpa [b] using hzero P n
      · have he : j=1 := by omega
        subst j
        simpa [b] using hb
    have hglob (j : ℕ) (hj : j ≤ 1) : P.DensityBound n j (fun _=>Z+Q) :=
      P.density_bound_mono (hb0 j hj) (fun t ht=>by
        by_cases he : j=0
        · simp [b,he,hQ]
        · simpa only [b,if_neg he] using (hQb n t ht).trans (le_add_of_nonneg_left hZ))
    obtain ⟨hpath,hnreg⟩ := P.rank_reg n 1 le_rfl hJ hreg (Z+Q) (add_nonneg hZ hQ) hglob
    obtain ⟨hF,hFc,_,_,hFb⟩ := hfield P n (Z+Q) (add_nonneg hZ hQ) hreg hglob
      (b n) (hbnon n) hb0
    have ha : ContinuousOn (fun t=>1+C*u n t) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul (huc n))
    have han (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ 1+C*u n t :=
      add_nonneg zero_le_one (mul_nonneg hC (hun n t ht))
    have hp := P.first_path_bound n (fun t=>1+C*u n t) ha han hpath hF hFc
      (fun t q hq=>by simpa [b] using (hFb 1 le_rfl le_rfl t q hq).1)
    have hpb : P.PathBound n 1 (fun t=>U+V*∫ r in 0..t,u n r) :=
      P.path_bound_mono hp (variant_first_majorant_algebra hT hK hC (u n) (huc n) (hun n))
    have ht' := htransport P n _ hpath hpb
    refine ⟨hpath,hnreg,hpb,?_⟩
    apply P.density_bound_mono ht'
    intro t ht
    rw [hus]
    change W*(U+V*∫ r in 0..t,u n r) ≤ A₀+K₀*∫ r in 0..t,u n r
    unfold K₀ A₀
    nlinarith [hA]
  have hall (n : ℕ) : P.DensityReg n 1 ∧ P.DensityBound n 1 (u n) := by
    induction n with
    | zero =>
      refine ⟨P.initial_reg 1 hJ,?_⟩
      apply P.density_bound_mono (P.initial_bound 1 hJ)
      intro t ht
      rw [hu0]; unfold A₀
      linarith [mul_nonneg hW hU]
    | succ n ih =>
      obtain ⟨_,h1,_,h2⟩ := Hstep n ih.1 ih.2
      exact ⟨h1,h2⟩
  intro n
  obtain ⟨hr,_,hp,_⟩ := Hstep n (hall n).1 (hall n).2
  refine ⟨(hall n).1,hr,?_,?_⟩
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · exact P.density_bound_mono (hzero P n) (fun _ _=>by unfold D; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ])
    · have he : j=1 := by omega
      subst j
      exact P.density_bound_mono (hall n).2 (fun t ht=>(hQb n t ht).trans (by unfold D; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]))
  · apply P.path_bound_mono hp
    intro t ht
    have H := variant_primitive_le_const hT hQ (u n) (huc n) (hQb n) t ht
    calc
      _  ≤  U+V*(T*Q) := add_le_add le_rfl (mul_le_mul_of_nonneg_left H hV)
      _  ≤  D := by unfold D; nlinarith

end VariantJointPicard
end RieszChaos.ProofsB
