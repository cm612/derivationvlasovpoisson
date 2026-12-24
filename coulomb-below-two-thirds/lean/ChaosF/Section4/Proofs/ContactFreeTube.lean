module
public import ChaosF.Section4.Proofs.ContactEnvelopeSum

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

/-- A deterministic tube test for the slow free-flight array gives a tube
test on the selected contact marks. The arbitrary starting point and time
of the new tube are rebased to the step using any one contact in it. -/
theorem contact_tubes_from_free {n N : ℕ} (Z : Config N) (Del : Finset (Fin N))
    (h H r R a M V₀ V₁ : ℝ) (hh : 0≤h) (hh1 : h≤1) (ha : 0≤a)
    (hr : 0≤r) (hrR : r≤R) (hM : 0≤M) (hV : V₁≤2*(N:ℝ)^3)
    (hbox : ∀ i, ‖(Z i).1‖≤(N:ℝ)^3)
    (hbox' : h*logScale N^2 + 20*r + a*(2*(N:ℝ)^3)≤(N:ℝ)^3)
    (hlen : ∀ v : Pos,V₀≤‖v‖→‖v‖≤V₁→
      a≤10*H*logScale N^2/(logScale N^2+‖v‖))
    (hTube : ∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3→
      ∀ u₀∈Icc (-1:ℝ) 1,∀ l∈Icc 0 (10*H*logScale N^2/(logScale N^2+‖v‖)),
      ((Delᶜ.filter fun i=>‖(Z i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Z i).1+u•(Z i).2)‖≤20*R).card:ℝ)≤M)
    (t : Fin n→ℝ) (i : Fin n→Fin N) (hi : Function.Injective i)
    (ht : ∀ j,t j∈Icc 0 h) (hslow : ∀ j, i j∉Del ∧ ‖(Z (i j)).2‖≤logScale N^2) :
    ContactTubes t (fun j=>(Z (i j)).1+t j•(Z (i j)).2) a (20*r) M V₀ V₁ := by
  classical
  intro u₀ x v hv₀ hv₁
  let S := Finset.univ.filter fun j=>t j∈Icc u₀ (u₀+a) ∧
     ‖x+(t j-u₀)•v-((Z (i j)).1+t j•(Z (i j)).2)‖≤20*r
  change (S.card:ℝ)≤M
  by_cases hS : S.Nonempty
  · obtain ⟨j₀,hj₀⟩ := hS
    let w := max u₀ 0
    let x' := x+(w-u₀)•v
    let l := min (u₀+a) h-w
    have ht₀ := (Finset.mem_filter.mp hj₀).2.1
    have ht₀' := ht j₀
    have hw : 0≤w := le_max_right _ _
    have hwt₀ : w≤t j₀ := max_le ht₀.1 ht₀'.1
    have hl : 0≤l := sub_nonneg.mpr (hwt₀.trans (le_min ht₀.2 ht₀'.2))
    have hla : l≤a := by
      unfold l w
      linarith [min_le_left (u₀+a) h,le_max_left u₀ 0]
    have hw1 : w≤1 := hwt₀.trans (ht₀'.2.trans hh1)
    have hv : ‖v‖≤2*(N:ℝ)^3 := hv₁.trans hV
    have hreb (q : ℝ) : x'+(q-w)•v=x+(q-u₀)•v := by
      unfold x'; rw [add_assoc,←add_smul]; congr 2; ring
    have hx' : ‖x'‖≤2*(N:ℝ)^3 := by
      let y₀ := (Z (i j₀)).1+t j₀•(Z (i j₀)).2
      have hy₀ : ‖y₀‖≤(N:ℝ)^3+h*logScale N^2 := by
        unfold y₀
        refine (norm_add_le _ _).trans (add_le_add (hbox _) ?_)
        rw [norm_smul,Real.norm_of_nonneg ht₀'.1]
        exact mul_le_mul ht₀'.2 (hslow j₀).2 (norm_nonneg _) hh
      have hdist : ‖x'+(t j₀-w)•v-y₀‖≤20*r := by
        rw [hreb]
        exact (Finset.mem_filter.mp hj₀).2.2
      have hlen₀ : 0≤t j₀-w := sub_nonneg.mpr hwt₀
      have hlen₁ : t j₀-w≤a := by unfold w; linarith [ht₀.2,le_max_left u₀ 0]
      have hmove : ‖(t j₀-w)•v‖≤a*(2*(N:ℝ)^3) := by
        rw [norm_smul,Real.norm_of_nonneg hlen₀]
        exact mul_le_mul hlen₁ hv (norm_nonneg _) ha
      calc
        _ = ‖(x'+(t j₀-w)•v-y₀)+y₀-(t j₀-w)•v‖ := by congr 1; abel
        _ ≤ ‖(x'+(t j₀-w)•v-y₀)+y₀‖+‖(t j₀-w)•v‖ := norm_sub_le _ _
        _ ≤ (‖x'+(t j₀-w)•v-y₀‖+‖y₀‖)+‖(t j₀-w)•v‖ :=
          add_le_add_left (norm_add_le _ _) _
        _ ≤ _ := by linarith
    let A := Delᶜ.filter fun k=>‖(Z k).2‖≤logScale N^2 ∧
      ∃ u∈Icc w (w+l),‖x'+(u-w)•v-((Z k).1+u•(Z k).2)‖≤20*R
    have hsub : S.image i⊆A := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hj₁,hj₂⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hslow j).1,(hslow j).2,t j,?_ ,?_⟩
      · refine ⟨max_le hj₁.1 (ht j).1,?_⟩
        have he : w+l=min (u₀+a) h := by unfold l; ring
        rw [he]
        exact le_min hj₁.2 (ht j).2
      · rw [hreb]
        exact hj₂.trans (mul_le_mul_of_nonneg_left hrR (by norm_num))
    have hcard : (S.image i).card=S.card := Finset.card_image_of_injective _ hi
    have htube := hTube x' v hx' hv w ⟨by linarith,hw1⟩ l ⟨hl,hla.trans (hlen v hv₀ hv₁)⟩
    have hsCard : S.card≤A.card := by rw [←hcard]; exact Finset.card_le_card hsub
    exact (by exact_mod_cast hsCard : (S.card:ℝ)≤A.card).trans htube
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS,hM]

end ChaosF.Proofs
