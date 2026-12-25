module

public import ChaosF.Section9.Proofs.LngAColourAll
public import ChaosF.Section9.Proofs.LngCLaunchBalls
public import ChaosF.Section9.Proofs.LngALaunchSize
public import ChaosF.Section9.Proofs.LngALaunchSpeed
public import ChaosF.Section9.Proofs.LngAMarks

/-! # Combining the launch tests before group closure -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set
open RepulsiveChaos (productLaw)

lemma lngA_launch_main (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ)
    (hd : 2 ≤ (m₀ : ℝ) * (62*eta)) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ CR : ℝ, 1 ≤ CR → ∃ mc : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ,
      ∀ P : Pm, P.m₀ = m₀ → P.m = m → mc ≤ P.mc → C₁ ≤ P.C →
      ∀ f, ChaosData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
      ∀ β, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ,
        likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            (∀ D : Block N, D.γ 0 = Z → ∀ i, i ∉ O → (grp D i).card ≤ m₀) ∧
            ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.β = β → D.k = k → D.γ 0 = Z →
              O ⊆ D.O → Closed D D.O → LaunchTests P D := by
  by_cases hpad : 0 < pad
  case neg => exact ⟨1,one_pos,fun _ _ => ⟨0,1,one_pos,0,
    fun _ _ _ _ _ _ hf => (hpad hf.pad_pos).elim⟩⟩
  obtain ⟨A,hA,N₁,h₁⟩ := lngA_launch_size T pad Cf cf (a+1+1) (by linarith) m₀ hd
  obtain ⟨B,hB,mc,C,hC,N₂,h₂⟩ := lngA_colour_all T pad Cf cf (a+1+1) (by linarith) m₀ (m+1)
  obtain ⟨M,hM,h₃⟩ := lngA_marks T pad Cf cf a ha
  refine ⟨A+B+M, by positivity, ?_⟩
  intro CR hCR
  obtain ⟨C',hC',N₃,hmark⟩ := h₃ CR hCR
  obtain ⟨N₄,h₄⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨N₅,h₅⟩ := lngC_launch_balls
  refine ⟨mc+43, 10^11*C+C', by positivity,N₁+N₂+N₃+N₄+N₅,?_⟩
  intro P hPm₀ hPm hPmc hPC f hf φ hφ β hβ N hn hN t₀ ht k hk hk'
  obtain ⟨G₁,hG₁,hsize⟩ := h₁ f hf φ hφ N (by omega) hN t₀ ht
  obtain ⟨G₂,hG₂,htube⟩ := h₂ f hf φ hφ N (by omega) hN t₀ ht
  obtain ⟨G₃,hG₃,hspd⟩ := hmark β hβ f hf φ hφ N (by omega) hN t₀ ht k hk hk'
  refine ⟨(G₁ ∩ G₂) ∩ G₃, lngA_inter hN (lngA_inter hN hG₁ hG₂) hG₃, ?_⟩
  intro Z hZ
  obtain ⟨O₁,hO₁,hgroup⟩ := hsize Z hZ.1.1
  obtain ⟨O₂,hO₂,hcol⟩ := htube Z hZ.1.2
  obtain ⟨O₃,hO₃,hvel⟩ := hspd Z hZ.2
  let O := O₁ ∪ O₂ ∪ O₃
  have h1 : O₁ ⊆ O := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have h2 : O₂ ⊆ O := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have h3 : O₃ ⊆ O := fun _ h => Finset.mem_union_right _ h
  refine ⟨O, ?_, fun D he i hi => hgroup D he i (fun h => hi (h1 h)), ?_⟩
  · calc
      (O.card : ℝ) ≤ ((O₁ ∪ O₂).card : ℝ) + O₃.card := by
        exact_mod_cast Finset.card_union_le (O₁ ∪ O₂) O₃
      _ ≤ ((O₁.card : ℝ)+O₂.card) + O₃.card :=
        add_le_add (by exact_mod_cast Finset.card_union_le O₁ O₂) le_rfl
      _ ≤ _ := by rw [add_mul,add_mul]; exact add_le_add (add_le_add hO₁ hO₂) hO₃
  intro D hφD htD hβD hkD hZD hO hclosed
  subst φ t₀ β k Z
  have hsz := fun i (hi : i ∉ D.O) => hgroup D rfl i (fun h => hi (hO (h1 h)))
  obtain ⟨hs,hm⟩ := hvel D.O (h3.trans hO)
  let Q : Pm := {P with m := m+1, mc := mc, C := C}
  obtain ⟨hu,hsec,hstr⟩ := hcol Q D rfl le_rfl le_rfl rfl rfl rfl (h2.trans hO) hclosed hsz
  obtain ⟨_,_,_,hsmall,hCf⟩ := h₄ N (by omega) hN
  have hs' := lngA_launch_speed hf hN D hφ ht hsmall hCf hs
  obtain ⟨hb,hbs,hbp⟩ := h₅ N (by omega) hN Q P D (Nat.succ_pos _) hC
    (show 10^11*C ≤ P.C by linarith) (show mc + 3 ≤ P.mc by omega)
    (fun i hi => (hs i hi).2) hs' hu hsec
  have hL := st_logScale_one hN
  have hLc : Q.Lc N ≤ P.Lc N :=
    mul_le_mul (show C ≤ P.C by linarith) (pow_le_pow_right₀ hL (show mc ≤ P.mc by omega))
      (pow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hdeg : P.m ≤ Q.m := hPm.le.trans (Nat.le_succ _)
  have mono := fun R g hg => lngA_tube_mono hN Q P D.φ D.t₀ (D.γ 0) D.O D.O R g hg hdeg hLc
    (Finset.Subset.refl _)
  refine ⟨by rwa [hPm₀], hs, hb, hbs, hbp, ?_, mono _ _ zero_le_one hu,
    mono _ _ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hsec,
    mono _ _ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hstr⟩
  intro V hV n hnv c
  refine (hm V hV n hnv c).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul (show C' ≤ P.C by linarith)
      (pow_le_pow_right₀ hL (show 40 ≤ P.mc by omega))
      (by positivity) (by linarith)
  · have hv : 0 < V := by
      obtain ⟨l,hl,_⟩ := hV
      rw [hl]
      exact mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos (by
        exact_mod_cast (show 0 < N by omega)) _)
    have hh := lngA_mk_HV_pos D.β N (by omega) D.k V hv
    exact add_nonneg zero_le_one (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh.le _)) (pow_nonneg hv.le _))

end ChaosF.Proofs
