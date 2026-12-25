module

public import ChaosF.Section9.Proofs.LngAReadyPhysical
public import ChaosF.Section9.Proofs.LngCReadySlabs
public import ChaosF.Section9.Proofs.LngATuple

/-! # Deterministic assembly of launch and slab tests on a common catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set
open RepulsiveChaos (productLaw)

def lngA_ready_event {N : ℕ} (P : Pm) (E : Env) (s : ℝ) (Z : Config N) : Prop :=
  ∃ O : Finset (Fin N), (O.card:ℝ) ≤ P.γ/4 * (P.CR * likelihoodScale N) ∧
    ∀ D : Block N, D.φ = E.φ → D.t₀ = s → D.β = E.β → D.k = P.CR * likelihoodScale N →
      D.γ 0 = Z → D.O = O → Closed D O ∧ LaunchTests P D ∧ SourceTests P D ∧ ListTests P D

lemma lngA_ready_tubes {P : Pm} {E : Env} {N : ℕ} {s : ℝ} {Z : Config N}
    (hp : 1 ≤ likelihoodScale N) (hc : 1 ≤ P.CR) (hg : P.γ ≤ 4) (hC : P.CR ≤ P.C)
    (h : lngA_ready_event P E s Z) :
    ∃ Er : Finset (Fin N), (Er.card : ℝ) ≤ P.C * likelihoodScale N ∧
      TubeCounts P E.φ s Z Er (fun _ => True) 1 := by
  obtain ⟨O,hO,hD⟩ := h
  let D : Block N := { φ := E.φ, t₀ := s, β := E.β, k := P.CR * likelihoodScale N, m₀ := 0, ζ := E.ζ, O := O, γ := fun _ => Z, tf := 0 }
  refine ⟨O, hO.trans ?_, (hD D rfl rfl rfl rfl rfl rfl).2.1.tubes⟩
  have hc' : 0 ≤ P.CR := by linarith
  have hp' : 0 ≤ likelihoodScale N := by linarith
  exact (mul_le_of_le_one_left (mul_nonneg hc' hp') (by linarith : P.γ / 4 ≤ 1)).trans
    (mul_le_mul_of_nonneg_right hC hp')

theorem lngA_ready_grid {T pad Cf cf a : ℝ} {P : Pm} {m : ℕ} {κ : ℝ} {B : Finset ℝ}
    (hP : P.Big m κ B) (hC : P.CR ≤ P.C) :
    ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      (∀ s ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a+1) 1 (productLaw E.f s N) G ∧
        ∀ Z ∈ G, lngA_ready_event P E s Z) →
      (∀ s ∈ Icc 0 T, SampleGood (a+1) 1 (productLaw E.f s N)
        {Z : Config N | ∀ i, ‖Z i‖ ≤ (N:ℝ)^2}) →
      Tested (N := N) E a mt fun Z te => ∀ g < nSteps (longLen T N) te,
        (∀ (k : ℝ) (O : Finset (Fin N)), ForceTests P (longBlock E Z te g k O) E.f) →
        ∃ (k : ℝ) (O : Finset (Fin N)), (O.card : ℝ) ≤ P.γ / 4 * k ∧
          Ready P (longBlock E Z te g k O) T pad Cf cf E.f := by
  classical
  by_cases ht : 0 < T
  case neg =>
    refine ⟨0,0,?_⟩
    intro E hE hT
    exact (ht (hT ▸ hE.data.T_pos)).elim
  obtain ⟨mt,N₀,hcat⟩ := lngC_ready_slabs T ht P.𝒵
  refine ⟨mt,N₀,?_⟩
  intro E hE hT N hn hN hs hb
  subst T
  obtain ⟨S,hS,hST,hmesh⟩ := hcat N hn hN
  choose G hG hgood using hs
  let A : ℝ → Set (Config N) := fun s => if h : s ∈ Icc 0 E.T then G s h else ∅
  let Bx : Set (Config N) := {Z | ∀ i, ‖Z i‖ ≤ (N:ℝ)^2}
  refine ⟨S,fun s => A s ∩ Bx,hS,?_,?_⟩
  · intro s h
    refine ⟨hST s h,lngA_inter hN ?_ (hb s (hST s h))⟩
    simpa only [A, dif_pos (hST s h)] using hG s (hST s h)
  intro te hte Z hZ hGZ g hg hforce
  have he : te ∈ Icc 0 E.T := by
    obtain ⟨l,rfl⟩ := hte
    exact ⟨le_min ht.le (by positivity), min_le_left _ _⟩
  have hat (s : ℝ) (hs' : s ∈ S) (hle : s ≤ te) : lngA_ready_event P E s (Z s) := by
    apply hgood s (hST s hs')
    simpa only [A, dif_pos (hST s hs')] using (hGZ s hs' hle).1
  obtain ⟨hstart,hslabs⟩ := hmesh te he g hg
  obtain ⟨_,h₁,h₂,_⟩ := lngA_ready_times ht hN he hg
  obtain ⟨O,hO,hD⟩ := hat _ hstart (h₁.trans h₂)
  let k := P.CR * likelihoodScale N
  let D := longBlock E Z te g k O
  have hzero : D.γ 0 = Z (startOf (longLen E.T N) g) := by simp [D,longBlock]
  obtain ⟨hcl,hL,hSrc,hLists⟩ := hD D rfl rfl rfl rfl hzero rfl
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  refine ⟨k,O,hO,hE.data,lngA_ready_physical hN hE hZ he hg k O hcl,?_,
    le_mul_of_one_le_left (by linarith : 0 ≤ likelihoodScale N) hP.pos.2.1,
    le_rfl,hL,hSrc,?_,hforce k O,hLists⟩
  · change ∀ i, ‖D.γ 0 i‖ ≤ (N:ℝ)^2
    rw [hzero]
    exact (hGZ _ hstart (h₁.trans h₂)).2
  · intro x hx l hl
    change l * sc (xT - x) N ≤ endOf (longLen E.T N) te g - startOf (longLen E.T N) g at hl
    exact lngA_ready_tubes hp hP.pos.2.1 hP.pos.2.2.2 hC
      (hat (startOf (longLen E.T N) g + l * sc (xT - x) N) (hslabs x hx l hl) (by linarith))

end ChaosF.Proofs
