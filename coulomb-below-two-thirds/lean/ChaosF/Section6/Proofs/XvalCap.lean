module
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.Proofs
open Set Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem freeze_glue_congr {N n : ℕ} (M : Fin n  →  Fin N × Fin N) (ξ : Fin N  →  Pos)
    (C : Finset (Fin n)) (e : Fin n) (ω ω' : Fin n  →  Pos × Pos)
    (he : ω e = ω' e) (hout : ∀ d, d  ∉  C  →  ω d = ω' d) :
    freeze M C e (glue M ξ ω) = freeze M C e (glue M ξ ω') := by
  classical
  funext l
  unfold freeze
  split_ifs with hf
  · rfl
  · unfold glue
    split_ifs with hleft hright
    · have hmem : hleft.choose  ∉  C.erase e := by
        intro hm
        exact hf ⟨_,hm,Or.inl hleft.choose_spec⟩
      have hh : ω hleft.choose = ω' hleft.choose := by
        by_cases hde : hleft.choose=e
        · simpa [hde] using he
        · exact hout _ (fun hm => hmem (Finset.mem_erase.mpr ⟨hde,hm⟩))
      rw [hh]
    · have hmem : hright.choose  ∉  C.erase e := by
        intro hm
        exact hf ⟨_,hm,Or.inr hright.choose_spec⟩
      have hh : ω hright.choose = ω' hright.choose := by
        by_cases hde : hright.choose=e
        · simpa [hde] using he
        · exact hout _ (fun hm => hmem (Finset.mem_erase.mpr ⟨hde,hm⟩))
      rw [hh]
    · rfl

theorem xval_cap_ind_proof (P : Prof) (hP : P.Ok) (Bs : ℕ  →  ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N  →  F.Setup s P Bs T pad Cf cf N  →  ∀ (Zh : Config N) (n : ℕ) (M : Fin n  →  Fin N × Fin N), IsMatching M  →  ∀ t₁ t₂, s ≤ t₁  →  t₁ ≤ t₂  →  t₂ ≤ F.θ  → 
      ∀ (ξ : Fin N  →  Pos) (C₁ : Finset (Fin n)) (e : Fin n), e ∈ C₁  →  (∀ ω, |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω e| ≤ C*sStar2 F.E N) ∧
        ∀ ω ω' : Fin n  →  Pos × Pos, ω e=ω' e  →  (∀ d, d ∉ C₁  →  ω d=ω' d)  →  F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω e=F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω' e := by
  obtain ⟨N₀,hsc⟩ := cap_scales Cf
  refine ⟨32*max 1 Cf*(2+max 0 (Bs 0)),by positivity,N₀,?_⟩
  intro F N s hN h Zh n M hM t₁ t₂ h₁ h₁₂ h₂ ξ C₁ e he
  have hprof : F.P.Ok := h.prof ▸ hP
  obtain ⟨heps,hρ,hR,hτ,hb,heρ,hρR,hs,hspace⟩ := hsc N hN F.E.β h.env.beta
  constructor
  · intro ω
    let Z := shift Zh (freeze M C₁ e (glue M ξ ω))
    have hm := cap_mult_unit s Z hprof (M e).1 (M e).2
    change |F.mult s Z (M e).1 (M e).2*F.work s Z (Icc t₁ t₂) (M e).1 (M e).2| ≤ _
    rw [abs_mul,abs_of_nonneg hm.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans
      (cap_work_abs s Z P Bs T pad Cf cf h hprof (M e).1 (M e).2 heps heρ hρR hs hspace t₁ t₂ h₁ h₁₂ h₂)
  · intro ω ω' heq hout
    unfold Pred.Xval
    rw [freeze_glue_congr M ξ C₁ e ω ω' heq hout]
end ChaosF.Proofs
