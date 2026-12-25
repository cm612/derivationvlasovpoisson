module

public import ChaosF.Section7.Proofs.ArrHatConditional
public import ChaosF.Section7.Proofs.ArrHatDefs
public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.ArrProbeTuple

/-! # The coarse precursor after resampling one offset of each disjoint tuple -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

variable {N n k : ℕ}

def arr_hat_Gate (F : Pred) (L : Restart N) (Zh : Config N) (i j : Fin N) : Prop :=
  ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0

structure arr_hat_Guard (F : Pred) (L : Restart N) (Bs : ℕ → ℝ) (χ : ℝ → ℝ)
    (Zh : Config N) (i j : Fin N) : Prop where
  fast : scBf N/4 ≤ spd F L false Zh i j
  row : arr_hat_Gate F L Zh i j → (4320*max 0 (Bs 1)) *
    (∑ k ∈ (Finset.univ.erase i).erase j, (F.Bw L.I.a Zh (Icc L.I.b L.T') i k +
      F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4
  jets : arr_hat_Gate F L Zh i j →
    ∀ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
      ‖Qhat F L χ Zh (shift Zh η) i j t‖ ≤ scRf N/2 ∧
      ‖deriv (Qhat F L χ Zh (shift Zh η) i j) t‖ ≤ spd F L false Zh i j

def arr_hat_visit (F : Pred) (L : Restart N) (χ : ℝ → ℝ) (r : ℝ)
    (i j : Fin N) (p : arr_hat_Space N) : Prop :=
  let Z := shift p.1 p.2
  Fine F L false Z (arr_hat_y F L χ p.1 Z) 1 r (Icc L.I.b L.T') i j

def arr_hat_event (F : Pred) (L : Restart N) (Bs : ℕ → ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (Q : (Fin (n + 2) → Phase) → Prop) (m : Fin (n + 2) → Fin N) (p : arr_hat_Space N) : Prop :=
  (∀ i, ‖p.2 i‖ ≤ 1) ∧ arr_hat_Guard F L Bs χ p.1 (m 1) (m 0) ∧
  arr_hat_visit F L χ r (m 1) (m 0) p ∧ Q fun a => shift p.1 p.2 (m a)

theorem arr_hat_update (M : Fin k → Fin (n + 2) → Fin N)
    (hM : Function.Injective (Function.uncurry M)) (Zh : Config N) (ξ η : Fin N → Pos) (e : Fin k) :
    (fun a => shift Zh (arr_hat_mix (Finset.univ.image fun d => M d 1) ξ η) (M e a)) =
      Function.update (fun a => shift Zh ξ (M e a)) 1
        (((shift Zh ξ (M e 1)).1 + scRf N • (ξ (M e 1) - η (M e 1))), (shift Zh ξ (M e 1)).2) := by
  funext a
  by_cases ha : a = 1
  · subst a
    have hi : M e 1 ∈ Finset.univ.image (fun d => M d 1) :=
      Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    simp only [Function.update_self,shift,arr_hat_mix,ite_eq_left hi,smul_sub,Prod.mk.injEq,and_true]
    abel
  · have hi : M e a ∉ Finset.univ.image (fun d => M d 1) := by
      intro hu
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hu
      have he : (d,(1 : Fin (n+2))) = (e,a) := hM hd
      exact ha (congrArg Prod.snd he).symm
    simp only [Function.update_of_ne ha,shift,arr_hat_mix,ite_eq_right hi]

theorem arr_hat_coarse_pair {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf r Λ : ℝ}
    {F : Pred} {L : Restart N} {χ : ℝ → ℝ}
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hR : 32 * scRf N ≤ scBf N)
    (hr : 2*r ≤ scRf N/2) (Zh : Config N) (ξ η : Fin N → Pos)
    (hξ : ∀ i, ‖ξ i‖ ≤ 1) (hη : ∀ i, ‖η i‖ ≤ 1) (i j : Fin N)
    (hg : arr_hat_Guard F L Bs χ Zh i j)
    (hv : arr_hat_visit F L χ r i j (Zh,ξ)) :
    scBf N/4 ≤ ‖(F.rel L.I.a (shift Zh η) j i F.α).2‖ ∧
      ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
        ‖(F.rel L.I.a (shift Zh η) j i t).1‖ ≤ 20 * scRf N := by
  let s := L.I.a
  let Z := shift Zh ξ
  let Y := shift Zh η
  have hX (t) (ht : t ∈ Icc F.α F.θ) :
      ‖F.rel s Z i j t - F.rel s Y i j t‖ ≤ 8*scRf N := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F.rel s Zh i j t) _).trans ?_
    rw [norm_sub_rev (F.rel s Zh i j t)]
    linarith only [nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t ht,
      nc_shift_bound s P Bs T pad Cf cf h hexp Zh η hη i j t ht]
  obtain ⟨_,hf,t,ht,hy⟩ := hv
  change scBf N / 2 ≤ ‖(F.rel s Z i j F.α).2‖ at hf
  have hR₀ : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · have ha := (norm_snd_le _).trans (hX F.α ⟨le_rfl,h.ok.order⟩)
    rw [Prod.snd_sub] at ha
    rw [Pred.rel,Prod.snd_sub,norm_sub_rev]
    change scBf N/4 ≤ ‖(F.rel s Y i j F.α).2‖
    linarith only [hR,hf,ha, (abs_le.mp (abs_norm_sub_norm_le
      (F.rel s Z i j F.α).2 (F.rel s Y i j F.α).2)).2]
  have ht' : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have ht'' : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans ht'.1,ht'.2⟩
  have hδ := div_nonneg hR₀ hb
  refine ⟨t,ht'',by linarith [ht.1],by linarith [ht.2],?_⟩
  let V := (F.dz s Z i j t).1
  let X := (F.rel s Z i j t).1
  let U := (F.rel s Y i j t).1
  let D := if F.mult s Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  have hd : ‖D‖ ≤ scRf N/2 := by
    unfold D
    split_ifs with hm
    · rw [norm_zero]; positivity
    · exact (hg.jets ⟨ξ,hξ,hm⟩ ξ hξ t ht).1
  change ‖V+D‖ ≤ 1*r at hy
  have h₁ := norm_sub_le (V+D) D
  rw [add_sub_cancel_right] at h₁
  have h₂ : ‖V-X‖ ≤ 2*scRf N := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht').1
  have h₃ : ‖X-U‖ ≤ 8*scRf N := (norm_fst_le _).trans (hX t ht'')
  rw [Pred.rel,Prod.fst_sub,norm_sub_rev]
  change ‖U‖ ≤ 20*scRf N
  linarith only [h₁,h₂,h₃,hr,hy,hd,hR₀,(abs_le.mp (abs_norm_sub_norm_le V X)).1,
    (abs_le.mp (abs_norm_sub_norm_le X U)).1]

end ChaosF.Proofs
