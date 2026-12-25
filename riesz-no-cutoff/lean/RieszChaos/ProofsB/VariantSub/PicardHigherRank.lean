module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.PicardFirstRank

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval
namespace VariantJointPicard

/-- Uniform higher-order rank induction, with the lower jets frozen.
Both characteristic and density updates remain linear in the
previous rank's highest derivative. The Volterra primitive majorant
has a rank-independent bound without shrinking the time window. -/
theorem uniform_higher_rank {J : ℕ} {T R K A : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ J)
    (D₀ : ℝ) (hD₀ : 1 ≤ D₀)
    (hprev : ∀ {ell : ℕ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s) n,
      P.DensityReg n (k-1) ∧ P.PathReg n (k-1) ∧
      (∀ j ≤ k-1,P.DensityBound n j (fun _=>D₀)) ∧
      ∀ j : ℕ,1 ≤ j → j ≤ k-1 → P.PathBound n j (fun _=>D₀)) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)}
      (P : VariantJointPicard J ell T R K A s) n,
      P.DensityReg n k ∧ P.PathReg n k ∧
      (∀ j ≤ k,P.DensityBound n j (fun _=>D)) ∧
      ∀ j : ℕ,1 ≤ j → j ≤ k → P.PathBound n j (fun _=>D) := by
  obtain ⟨C,hC,hfield⟩ := field_step (J:=J) k
  let D := 1+A+D₀+C*D₀
  have hD : 1 ≤ D := by unfold D; nlinarith [mul_nonneg hC (by linarith : 0 ≤ D₀)]
  have hAD : A ≤ D := by unfold D; nlinarith [mul_nonneg hC (by linarith : 0 ≤ D₀)]
  have hDle : D₀ ≤ D := by unfold D; nlinarith [mul_nonneg hC (by linarith : 0 ≤ D₀)]
  have hDfield : 1+C*D₀ ≤ D := by unfold D; linarith
  obtain ⟨B,hB,htransport⟩ := transport_top (K:=K) hT hR k hk hk4 D hD hAD
  let L := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
  let E := Real.exp (L*T)
  let U := 2*L*T*E
  let V := L*C*E
  let W := B^10*L
  let A₀ := A+W*(1+U+A)+1
  let K₀ := W*V
  have hL : 0 ≤ L := by unfold L; positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg hB _) hL
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hK₀ : 0 ≤ K₀ := mul_nonneg hW hV
  obtain ⟨u,huc,hun,hu0,hus,hub⟩ := w1_picard_primitive_bound hT hA₀ hK₀
  let Q := A₀*Real.exp (2*K₀*T)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hQb (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : u n t ≤ Q :=
    (hub n t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*K₀))) hA₀)
  let D' := 1+D₀+Q+U+V*T*Q
  have hD' : 1 ≤ D' := by unfold D'; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  refine ⟨D',hD',?_⟩
  intro ell s P
  let b := fun n j t=>if j=k then u n t else D₀
  have hbnon (n j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ b n j t := by
    by_cases he : j=k
    · simp [b,he,hun n t ht]
    · simp [b,he,show 0 ≤ D₀ by linarith]
  have hlo (n : ℕ) (j : ℕ) (hj : 1 ≤ j) (hjk : j<k) : P.PathBound n j (fun _=>D) :=
    P.path_bound_mono ((hprev P n).2.2.2 j hj (by omega)) (fun _ _=>hDle)
  have Hstep (n : ℕ) (hreg : P.DensityReg n k) (hb : P.DensityBound n k (u n)) :
      P.PathReg n k ∧ P.DensityReg (n+1) k ∧
      P.PathBound n k (fun t=>U+V*∫ r in 0..t,u n r) ∧ P.DensityBound (n+1) k (u (n+1)) := by
    have hb0 (j : ℕ) (hj : j ≤ k) : P.DensityBound n j (b n j) := by
      by_cases he : j=k
      · subst j
        simpa [b] using hb
      · simpa [b,he] using (hprev P n).2.2.1 j (by omega)
    have hglob (j : ℕ) (hj : j ≤ k) : P.DensityBound n j (fun _=>D₀+Q) :=
      P.density_bound_mono (hb0 j hj) (fun t ht=>by
        by_cases he : j=k
        · simpa only [b,if_pos he] using (hQb n t ht).trans (le_add_of_nonneg_left (by linarith : 0 ≤ D₀))
        · simp [b,he,hQ])
    obtain ⟨hpath,hnreg⟩ := P.rank_reg n k (by omega) hk4 hreg (D₀+Q)
      (add_nonneg (by linarith) hQ) hglob
    obtain ⟨_,_,hF,hFc,hFb⟩ := hfield P n (D₀+Q) (add_nonneg (by linarith) hQ) hreg hglob
      (b n) (hbnon n) hb0
    have ha : ContinuousOn (fun t=>1+C*u n t) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul (huc n))
    have han (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ 1+C*u n t :=
      add_nonneg zero_le_one (mul_nonneg hC (hun n t ht))
    have hflo (j : ℕ) (hj : 1 ≤ j) (hjk : j<k) (t : ℝ) (q : ParameterSpace ell×Phase) (hq : q.1 ∈ s) :
        ‖iteratedFDeriv ℝ j (P.fullField n t) q‖ ≤ D := by
      have H := (hFb j hjk.le hj t q hq).2
      simp only [b,if_neg (show j≠k by omega)] at H
      exact H.trans hDfield
    have hp := P.top_path_bound n k hk D hD (fun t=>1+C*u n t) ha han hpath hF hFc
      (hlo n) hflo (fun t q hq=>by simpa [b] using (hFb k le_rfl (by omega) t q hq).2)
    have hpb : P.PathBound n k (fun t=>U+V*∫ r in 0..t,u n r) :=
      P.path_bound_mono hp (variant_top_majorant_algebra hT hL hC (u n) (huc n) (hun n))
    have ht' := htransport P n _ hpath (hlo n) hpb
    refine ⟨hpath,hnreg,hpb,?_⟩
    apply P.density_bound_mono ht'
    intro t ht
    rw [hus]
    change W*(1+(U+V*∫ r in 0..t,u n r)+A) ≤ A₀+K₀*∫ r in 0..t,u n r
    unfold A₀ K₀
    nlinarith [hA]
  have hall (n : ℕ) : P.DensityReg n k ∧ P.DensityBound n k (u n) := by
    induction n with
    | zero =>
      refine ⟨P.initial_reg k hk4,?_⟩
      apply P.density_bound_mono (P.initial_bound k hk4)
      intro t ht
      rw [hu0]; unfold A₀
      linarith [mul_nonneg hW (by linarith : 0 ≤ 1+U+A)]
    | succ n ih =>
      obtain ⟨_,h1,_,h2⟩ := Hstep n ih.1 ih.2
      exact ⟨h1,h2⟩
  intro n
  obtain ⟨hr,_,hp,_⟩ := Hstep n (hall n).1 (hall n).2
  have hD₀' : D₀ ≤ D' := by unfold D'; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  have hQ' : Q ≤ D' := by unfold D'; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  refine ⟨(hall n).1,hr,?_,?_⟩
  · intro j hj
    by_cases he : j=k
    · subst j
      exact P.density_bound_mono (hall n).2 (fun t ht=>(hQb n t ht).trans hQ')
    · exact P.density_bound_mono ((hprev P n).2.2.1 j (by omega)) (fun _ _=>hD₀')
  · intro j hj hjk
    by_cases he : j=k
    · subst j
      apply P.path_bound_mono hp
      intro t ht
      have H := variant_primitive_le_const hT hQ (u n) (huc n) (hQb n) t ht
      calc
        _  ≤  U+V*(T*Q) := add_le_add le_rfl (mul_le_mul_of_nonneg_left H hV)
        _  ≤  D' := by unfold D'; nlinarith
    · exact P.path_bound_mono ((hprev P n).2.2.2 j hj (by omega)) (fun _ _=>hD₀')

/-- Any finite rank on the same short interval. The constant may
depend on the rank, but there is no further restriction on the time. -/
theorem uniform_rank {J : ℕ} {T R K A : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (k : ℕ) (hk : 1 ≤ k) (hkJ : k ≤ J) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)}
      (P : VariantJointPicard J ell T R K A s) n,
      P.DensityReg n k ∧ P.PathReg n k ∧
      (∀ j ≤ k,P.DensityBound n j (fun _=>D)) ∧
      ∀ j : ℕ,1 ≤ j → j ≤ k → P.PathBound n j (fun _=>D) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk₀ : k=0
    · subst k
      obtain ⟨D,hD,H⟩ := uniform_first_rank hkJ hT hR hK hA
      refine ⟨D,hD,fun P n=>⟨(H P n).1,(H P n).2.1,(H P n).2.2.1,?_⟩⟩
      intro j hj hj₁
      have hj' : j=1 := by omega
      subst j
      exact (H P n).2.2.2
    · obtain ⟨D,hD,H⟩ := ih (by omega) (by omega)
      exact uniform_higher_rank hT hR hK hA (k+1) (by omega) hkJ D hD
        (fun P n=>by simpa only [Nat.add_sub_cancel] using H P n)

end VariantJointPicard
end RieszChaos.ProofsB
