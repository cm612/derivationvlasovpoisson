module
public import ChaosF.Section5.Proofs.LagReferenceBounds

@[expose] public section
namespace ChaosF.Proofs
open CoulombCutoff Set

/-- Two shifted reference paths, viewed as functions of the joint pair
increment, satisfy the uniform derivative bounds used in the shell
chain estimate. The norm on the pair is the product max norm. -/
theorem piece_path_jets (C : ℝ) (hC : 0≤C) :
    ∃ L : ℝ, 1≤L ∧ ∀ {T pad c : ℝ} {f : ℝ → Phase → ℝ}
      {φ : ℝ → ℝ → Phase → Phase}, ChaosData T pad C c f →
      RepulsiveChaos.ReferenceFlow T pad f φ → ∀ {t v h : ℝ}, 0<v → v≤1 → 0≤h → h≤v →
      t∈RepulsiveChaos.paddedWindow T pad →
      (∀ σ∈Icc (0:ℝ) 1,t+v*σ∈Icc (-pad/2) (T+pad/2)) →
      ∀ z z' : Phase,∀ u∈Icc (0:ℝ) v,
      let g := fun e : Phase×Phase=>φ (t+u) t (z+(h • e.1.1,e.1.2))
      let g' := fun e : Phase×Phase=>φ (t+u) t (z'+(h • e.2.1,e.2.2))
      ContDiff ℝ 3 g ∧ ContDiff ℝ 3 g' ∧
      ∀ n,1≤n → n≤3 → ∀ s,
        (‖iteratedFDeriv ℝ n g s‖≤L ∧ ‖iteratedFDeriv ℝ n g' s‖≤L) ∧
        ‖iteratedFDeriv ℝ n (fun e=>(g e).1-(g' e).1) s‖≤L*v := by
  obtain ⟨B,hB,h⟩ := lagReference_bounds C hC
  let L := 1+2*B
  refine ⟨L,by dsimp [L]; linarith,?_⟩
  intro T pad c f φ hf hφ t v h₀ hv hv1 hh hhv ht hwin z z' u hu
  let G := fun e : Phase=>φ (t+u) t (z+(h₀ • e.1,e.2))
  let G' := fun e : Phase=>φ (t+u) t (z'+(h₀ • e.1,e.2))
  obtain ⟨hc,hb⟩ := h hf hφ hv hv1 hh hhv ht hwin z u hu
  obtain ⟨hc',hb'⟩ := h hf hφ hv hv1 hh hhv ht hwin z' u hu
  let P := ContinuousLinearMap.fst ℝ Phase Phase
  let V := ContinuousLinearMap.snd ℝ Phase Phase
  have hP : ‖P‖≤1 := P.opNorm_le_bound zero_le_one fun s=>by simpa [P] using norm_fst_le s
  have hV : ‖V‖≤1 := V.opNorm_le_bound zero_le_one fun s=>by simpa [V] using norm_snd_le s
  have h1 : ContDiff ℝ 3 (G ∘ P) := hc.comp P.contDiff
  have h2 : ContDiff ℝ 3 (G' ∘ V) := hc'.comp V.contDiff
  refine ⟨h1,h2,?_⟩
  intro n hn hn3 s
  have hbG (e : Phase) : ‖iteratedFDeriv ℝ n G e‖≤B := by
    rw [show G=(fun e=>((G e).1,(G e).2)) from rfl,
      iteratedFDeriv_prodMk hc.fst.contDiffAt hc.snd.contDiffAt (by exact_mod_cast hn3),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le ((hb n hn hn3 e).1.trans (mul_le_of_le_one_right hB hv1)) (hb n hn hn3 e).2
  have hbG' (e : Phase) : ‖iteratedFDeriv ℝ n G' e‖≤B := by
    rw [show G'=(fun e=>((G' e).1,(G' e).2)) from rfl,
      iteratedFDeriv_prodMk hc'.fst.contDiffAt hc'.snd.contDiffAt (by exact_mod_cast hn3),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le ((hb' n hn hn3 e).1.trans (mul_le_of_le_one_right hB hv1)) (hb' n hn hn3 e).2
  have hb1 : ‖iteratedFDeriv ℝ n (G ∘ P) s‖≤B := by
    have hh := norm_iteratedFDeriv_affine_le G P 0 n (hc.of_le (by exact_mod_cast hn3)) s
    simp only [add_zero] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans (hbG _))
  have hb2 : ‖iteratedFDeriv ℝ n (G' ∘ V) s‖≤B := by
    have hh := norm_iteratedFDeriv_affine_le G' V 0 n (hc'.of_le (by exact_mod_cast hn3)) s
    simp only [add_zero] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hV)).trans (hbG' _))
  have hp1 : ‖iteratedFDeriv ℝ n ((fun e=>(G e).1) ∘ P) s‖ ≤ B*v := by
    have hh := norm_iteratedFDeriv_affine_le (fun e=>(G e).1) P 0 n (hc.fst.of_le (by exact_mod_cast hn3)) s
    simp only [add_zero] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans (hb n hn hn3 _).1)
  have hp2 : ‖iteratedFDeriv ℝ n ((fun e=>(G' e).1) ∘ V) s‖ ≤ B*v := by
    have hh := norm_iteratedFDeriv_affine_le (fun e=>(G' e).1) V 0 n (hc'.fst.of_le (by exact_mod_cast hn3)) s
    simp only [add_zero] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hV)).trans (hb' n hn hn3 _).1)
  refine ⟨⟨hb1.trans (by dsimp [L]; linarith),hb2.trans (by dsimp [L]; linarith)⟩,?_⟩
  change ‖iteratedFDeriv ℝ n (((fun e=>(G e).1) ∘ P)-((fun e=>(G' e).1) ∘ V)) s‖≤_
  have hgp := hc.fst.comp P.contDiff
  have hgp' := hc'.fst.comp V.contDiff
  rw [iteratedFDeriv_sub_apply (hgp.of_le (by exact_mod_cast hn3)).contDiffAt (hgp'.of_le (by exact_mod_cast hn3)).contDiffAt]
  exact (norm_sub_le _ _).trans (by dsimp [L]; nlinarith)

end ChaosF.Proofs
