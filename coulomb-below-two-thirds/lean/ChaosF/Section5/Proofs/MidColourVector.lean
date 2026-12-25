module
public import ChaosF.Section5.Proofs.MidColourSignTail
public import ChaosF.Setting.Basic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

abbrev MidCoord := Option (Bool×Fin 3)

noncomputable def midCoord (c : MidCoord) : (Phase×ℝ) →+ ℝ :=
  match c with
  | none => AddMonoidHom.snd Phase ℝ
  | some (false,j) => (PiLp.projₗ 2 (𝕜:=ℝ) (fun _ : Fin 3=>ℝ) j).toAddMonoidHom.comp
      ((AddMonoidHom.fst Pos Pos).comp (AddMonoidHom.fst Phase ℝ))
  | some (true,j) => (PiLp.projₗ 2 (𝕜:=ℝ) (fun _ : Fin 3=>ℝ) j).toAddMonoidHom.comp
      ((AddMonoidHom.snd Pos Pos).comp (AddMonoidHom.fst Phase ℝ))

theorem mid_coord_le (c : MidCoord) (x : Phase×ℝ) : |midCoord c x|≤‖x‖ := by
  rcases c with _|⟨b,j⟩
  · exact le_max_right _ _
  cases b
  · have h : |x.1.1 j|≤‖x.1.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1.1 j
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h : |x.1.2 j|≤‖x.1.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1.2 j
    exact h.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem mid_pos_norm_bound (x : Pos) (R : ℝ) (hR : 0≤R) (h : ∀ j,|x j|≤R) : ‖x‖≤2*R := by
  have hsum : ∑ j,|x j|^2≤3*R^2 := by
    calc _ ≤ ∑ _j : Fin 3,R^2 := sum_le_sum fun j _=>pow_le_pow_left₀ (abs_nonneg _) (h j) 2
         _ = _ := by simp
  have hsq := EuclideanSpace.norm_sq_eq x
  rw [show (∑ i,‖x.ofLp i‖^2)=∑ i,|x i|^2 by simp only [Real.norm_eq_abs]] at hsq
  nlinarith only [hsq,hsum,norm_nonneg x,sq_nonneg R,hR]

theorem mid_coord_norm_bound (x : Phase×ℝ) (R : ℝ) (hR : 0≤R)
    (h : ∀ c : MidCoord,|midCoord c x|≤R) : ‖x‖≤2*R := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le (max_le (mid_pos_norm_bound x.1.1 R hR (fun j=>h (some (false,j))))
    (mid_pos_norm_bound x.1.2 R hR (fun j=>h (some (true,j)))))
    (by rw [Real.norm_eq_abs]; exact (h none).trans (by linarith))

/-- A union bound over seven real coordinates yields a simultaneous
small-colour fluctuation estimate with the exact square-row scale. -/
theorem mid_colour_vector_tail {N : ℕ} (a : Fin N→Phase×ℝ) (σ L : ℝ)
    (hσ : 0<σ) (hL : 0≤L) (hs : ∑ k,‖a k‖^2≤σ^2) :
    ((univ.filter (fun c : Fin N→Bool=>2*L*σ<‖∑ k,if c k then a k else -a k‖)).card:ℝ)≤
      7*((2:ℝ)^N*(2*Real.exp (2-L))) := by
  let B := fun d : MidCoord=>univ.filter (fun c : Fin N→Bool=>L*σ≤|∑ k,if c k then midCoord d (a k) else -midCoord d (a k)|)
  have hB (d : MidCoord) : ((B d).card:ℝ)≤(2:ℝ)^N*(2*Real.exp (2-L)) := by
    apply mid_colour_sign_tail _ σ L hσ
    apply le_trans _ hs
    exact sum_le_sum fun k _=>by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mid_coord_le d (a k)) 2
  have hsub : (univ.filter (fun c : Fin N→Bool=>2*L*σ<‖∑ k,if c k then a k else -a k‖))⊆univ.biUnion B := by
    intro c hc
    by_contra! H
    have hpt (d : MidCoord) : ¬L*σ≤|∑ k,if c k then midCoord d (a k) else -midCoord d (a k)| := by
      intro hd
      exact H (mem_biUnion.mpr ⟨d,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)
    let x := ∑ k,if c k then a k else -a k
    have hx (d : MidCoord) : |midCoord d x|≤L*σ := by
      unfold x
      rw [map_sum]
      have he : (∑ k,midCoord d (if c k then a k else -a k))=∑ k,if c k then midCoord d (a k) else -midCoord d (a k) := by
        apply sum_congr rfl; intro k _; by_cases hk : c k <;> simp [hk]
      rw [he]; exact (lt_of_not_ge (hpt d)).le
    have hn := mid_coord_norm_bound x (L*σ) (by positivity) hx
    exact (not_lt_of_ge (hn.trans_eq (by ring))) (mem_filter.mp hc).2
  calc
    _ ≤ ((univ.biUnion B).card:ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ d : MidCoord,((B d).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=univ) (t:=B)
    _ ≤ ∑ _d : MidCoord,(2:ℝ)^N*(2*Real.exp (2-L)) := sum_le_sum fun d _=>hB d
    _ = _ := by norm_num [MidCoord,Fintype.card_option,Fintype.card_prod]

end ChaosF.Proofs
