module

public import RieszChaos.ProofsB.Cut.TreeShellBudget

public import RieszChaos.ProofsB.Cut.PathTreeShellIntegrated

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 680000 in
/-- After multiplying by the duration powers, the repeated seed shells
pay their separate (hR_*^{2d}) masses simultaneously. -/
theorem cut_path_tree_shell_mass (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (P S W : Type) [Fintype P] [Fintype S] [Fintype W]
    (T : CutForest (N := N) (P ⊕ (S ⊕ W)) m) (r : S → ℝ),
    (∀ a, 0 < r a ∧ r a ≤ signRstar D.row N) →
    ∀ G ⊆ cut_tri_good_marks D s N δ, MeasurableSet G →
    let h := signH D.row N
    let R := signRstar D.row N
    let d : ℝ := D.row.d
    let F := fun a => cut_tree_integrated_factor D n N s (T.child a) (T.parent (T.child a))
    (∏ a : S, ENNReal.ofReal ((r a)^(-1+d))) *
      (∫⁻ Z in G, (∏ a : P, F (.inl a) true none Z) *
        (∏ a : S, F (.inr (.inl a)) true (some (r a)) Z) *
        (∏ a : W, F (.inr (.inr a)) false none Z) ∂productLaw (D.F N) s N) ≤
      ((2*4^m : ℝ≥0∞)^Module.finrank ℝ ((P ⊕ (S ⊕ W)) → Pos)) *
      (C * ENNReal.ofReal ((N:ℝ)^η))^(Fintype.card P+Fintype.card S+Fintype.card W) *
      ENNReal.ofReal (h*R^(1+d))^Fintype.card P *
      ENNReal.ofReal (h*R^(2*d))^Fintype.card S *
      ENNReal.ofReal (signM D.row N)^Fintype.card W := by
  obtain ⟨δ,hδ,C,hC,H⟩ := cut_path_tree_shell_integrated D henv hloc m hη
  let J := ENNReal.ofReal (2^ (1+(D.row.d:ℝ)))
  refine ⟨δ,hδ,C + C*J,by unfold J; finiteness,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn P S W _ _ _ T r hr G hG hg h R d F
  let flag : P ⊕ (S ⊕ W) → Bool := Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => false))
  let shell : P ⊕ (S ⊕ W) → Option ℝ :=
    Sum.elim (fun _ => none) (Sum.elim (fun a => some (r a)) (fun _ => none))
  have hsh (a : P ⊕ (S ⊕ W)) (b : ℝ) (hb : shell a = some b) : 0 < b := by
    rcases a with a | a
    · simp [shell] at hb
    · rcases a with a | a
      · have he : r a = b := Option.some.inj hb
        exact he ▸ (hr a).1
      · simp [shell] at hb
  have H' := H s hs n hn (P ⊕ (S ⊕ W)) T flag shell hsh G hG hg
  let X := ENNReal.ofReal ((N:ℝ)^η)
  let A := (2*4^m : ℝ≥0∞)^Module.finrank ℝ ((P ⊕ (S ⊕ W)) → Pos)
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  let q := fun a : S => ENNReal.ofReal ((r a)^(-1+d))
  let L := fun a : S => ENNReal.ofReal ((2*r a)^(1+d))
  let H₁ := ENNReal.ofReal (R^(1+d))
  let H₂ := ENNReal.ofReal (h*R^(2*d))
  let M := ENNReal.ofReal (signM D.row N)
  have hc : Fintype.card {a : P ⊕ (S ⊕ W) // flag a = true} =
      Fintype.card P + Fintype.card S := by
    let e : {a : P ⊕ (S ⊕ W) // flag a = true} ≃ P ⊕ S :=
      { toFun := fun a => match a with
          | ⟨.inl p,_⟩ => .inl p
          | ⟨.inr (.inl s),_⟩ => .inr s
          | ⟨.inr (.inr _),h⟩ => by cases h
        invFun := Sum.elim (fun p => ⟨.inl p,rfl⟩) (fun s => ⟨.inr (.inl s),rfl⟩)
        left_inv := fun a => by rcases a with ⟨(_|(_|_)),h⟩ <;> first | rfl | simp [flag] at h
        right_inv := fun a => by cases a <;> rfl }
    rw [Fintype.card_congr e,Fintype.card_sum]
  simp_rw [Fintype.prod_sum_type,hc] at H'
  have Hfixed : (∫⁻ Z in G, (∏ a : P, F (.inl a) true none Z) *
        (∏ a : S, F (.inr (.inl a)) true (some (r a)) Z) *
        (∏ a : W, F (.inr (.inr a)) false none Z) ∂productLaw (D.F N) s N) ≤
      A * (((C*X*H₁)^Fintype.card P) *
        ((∏ a : S, C*X*L a) * (C*X*M)^Fintype.card W)) *
        ENNReal.ofReal h ^ (Fintype.card P+Fintype.card S) := by
    simpa only [F,flag,shell,Sum.elim_inl,Sum.elim_inr,ite_true,ite_false,Bool.false_eq_true,Option.elim,R,
      Finset.prod_const,Finset.card_univ,A,h,d,H₁,L,M,X,mul_assoc] using H'
  have he (a : S) : q a * (L a * ENNReal.ofReal h) ≤ J * H₂ :=
    cut_tree_shell_budget (hr a).1 (hr a).2 hd hh
  calc
    _ ≤ (∏ a, q a) * (A * (((C*X*H₁)^Fintype.card P) *
        ((∏ a : S, C*X*L a) * (C*X*M)^Fintype.card W)) *
        ENNReal.ofReal h ^ (Fintype.card P+Fintype.card S)) := mul_le_mul' le_rfl Hfixed
    _ = A * ((C*X)*(H₁*ENNReal.ofReal h))^Fintype.card P *
        (∏ a : S, (C*X)*(q a*(L a*ENNReal.ofReal h))) *
        (C*X*M)^Fintype.card W := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_add,mul_pow]
      ac_rfl
    _ ≤ A * (((C+C*J)*X)*(H₁*ENNReal.ofReal h))^Fintype.card P *
        (∏ _a : S, ((C+C*J)*X) * H₂) *
        (((C+C*J)*X)*M)^Fintype.card W := by
      refine mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl ?_) ?_) ?_
      · exact pow_le_pow_left' (mul_le_mul' (mul_le_mul' (le_add_of_nonneg_right zero_le) le_rfl) le_rfl) _
      · refine Finset.prod_le_prod fun a _ => ?_
        refine (mul_le_mul' le_rfl (he a)).trans ?_
        rw [← mul_assoc,mul_right_comm C]
        exact mul_le_mul' (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl) le_rfl
      · exact pow_le_pow_left' (mul_le_mul' (mul_le_mul' (le_add_of_nonneg_right zero_le) le_rfl) le_rfl) _
    _ = _ := by
      have heq : H₁*ENNReal.ofReal h = ENNReal.ofReal (h*R^(1+d)) := by
        rw [ENNReal.ofReal_mul hh,mul_comm]
      change _ = A * ((C+C*J)*X)^(Fintype.card P+Fintype.card S+Fintype.card W) *
        ENNReal.ofReal (h*R^(1+d))^Fintype.card P * H₂^Fintype.card S * M^Fintype.card W
      simp only [heq,Finset.prod_const,Finset.card_univ,pow_add,mul_pow]
      ring

end RieszChaos.ProofsB
