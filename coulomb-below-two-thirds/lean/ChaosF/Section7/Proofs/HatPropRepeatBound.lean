module

public import ChaosF.Section7.Proofs.ArrRepeatBound
public import ChaosF.Section7.Proofs.HatPropRepeatPositive
public import ChaosF.Section7.Proofs.W1HatFiniteIndex
public import ChaosF.Section7.Proofs.W1HatRepeatCore

/-! # Translated repeated-source incidence and cost -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

private theorem w2_rep_degree_backward {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) [DecidableRel R] (d : ℕ)
    (hs : ∀ i j, R i j → R j i) (h : ∀ i, (mkt_nf R S i).card ≤ d) :
    ∀ i, (mkt_nb R S i).card ≤ d := by
  intro i
  apply (Finset.card_le_card (t := mkt_nf R S i) ?_).trans (h i)
  intro j hj
  obtain ⟨hjS,hji⟩ := mkt_mem_nb.mp hj
  exact mkt_mem_nf.mpr ⟨hjS, hs _ _ hji⟩

theorem w2_rep_degree {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (S₀ S : Finset (Fin N)) (κ A B z : ℝ) (hz : z ∈ Set.Icc (F.E.ε N) (scRho N))
    (hd : arr_TubeData F L b Z κ A S)
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Yhat κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j)
    (hB : ∀ i ∈ S₀, (((S₀.erase i).filter fun k => L.I.near F.E b (Z i) (Z k)).card:ℝ) ≤ B)
    (U : Finset (Fin 3 → Fin N))
    (hu : ∀ e ∈ U, (∀ i, e i ∈ S) ∧
      Fine F L b Z Yhat κ z (Set.Icc L.I.b L.T') (e 0) (e 1) ∧
      S7.Ne F L b Z S₀ (e 0) (e 2)) (v : Fin N) :
    (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
  classical
  obtain ⟨S', hSS, hC⟩ := hd.coarse
  let R₁ (i j : Fin N) := i ∈ S ∧ j ∈ S ∧ (F.cgraph (L.I.from' b) Z 20).Adj i j
  let R₂ := S7.Ne F L b Z S₀
  let R₃ := fun (_ _ : Fin N) => False
  let d := ⌈A⌉₊ + ⌈B⌉₊
  have h₁ (i : Fin N) : (mkt_nf R₁ S i).card ≤ d := by
    by_cases hi : i ∈ S
    · have hsub : mkt_nf R₁ S i ⊆ F.ccomp (L.I.from' b) Z 20 i := by
        intro j hj
        obtain ⟨_, _, _, hadj⟩ := mkt_mem_nf.mp hj
        exact mem_filter.mpr ⟨mem_univ _, hadj.reachable⟩
      exact (Finset.card_le_card hsub).trans ((Nat.le_floor (hC.comp i (hSS hi))).trans
        ((Nat.floor_le_ceil A).trans (Nat.le_add_right _ _)))
    · have he : mkt_nf R₁ S i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (mkt_mem_nf.mp hj).2.1
      simp [he]
  have h₂ (i : Fin N) : (mkt_nf R₂ S i).card ≤ d := by
    by_cases hi : i ∈ S₀
    · have hsub : mkt_nf R₂ S i ⊆ (S₀.erase i).filter (fun k => L.I.near F.E b (Z i) (Z k)) := by
        intro j hj
        obtain ⟨_, _, hjS, hij, hnear⟩ := mkt_mem_nf.mp hj
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm, hjS⟩, hnear⟩
      exact (Finset.card_le_card hsub).trans ((Nat.le_floor (hB i hi)).trans
        ((Nat.floor_le_ceil B).trans (Nat.le_add_left _ _)))
    · have he : mkt_nf R₂ S i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (mkt_mem_nf.mp hj).2.1
      simp [he]
  have hsym₁ : ∀ i j, R₁ i j → R₁ j i :=
    fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  have hsym₂ : ∀ i j, R₂ i j → R₂ j i := by
    intro i j h
    exact ⟨h.2.1,h.1,h.2.2.1.symm,(pointwise_near_symm L.I F.E b _ _).mp h.2.2.2⟩
  have hdeg : MktBd S R₁ R₂ R₃ d :=
    ⟨h₁, w2_rep_degree_backward S R₁ d hsym₁ h₁,
      h₂, w2_rep_degree_backward S R₂ d hsym₂ h₂,
      fun _ => by simp [mkt_nf, R₃], fun _ => by simp [mkt_nb, R₃]⟩
  apply mkt_tuple_degree3 hdeg 0 (Or.inl rfl) U ?_ v
  intro e he
  obtain ⟨hS, hf, hn⟩ := hu e he
  exact ⟨hS, ⟨hS 0, hS 1, hAdj _ (hS 0) _ (hS 1) hf⟩, hn⟩


noncomputable def w2_rep_set {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ z : ℝ) : Finset (Fin 3 → Fin N) :=
  Finset.univ.filter fun e : Fin 3 → Fin N =>
    Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L b Z Yhat κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      S7.Ne F L b Z S₀ (e 0) (e 2)


def w2_RepTest {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (κ A : ℝ) (S : Finset (Fin N)) (j : Fin 3) : Prop :=
  ∃ (D : Finset (Fin N)), (∀ i ∈ S, i ∉ D) ∧ ∃ C ∈ Ioc 0 A, ∃ B ∈ Ioc 0 A,
    w2_hat_PositiveTest F L b Z Yhat D κ C (arr_rep_weight F L b j) (B*arr_rep_mass L)


theorem w2_rep_bound {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    {Z : Config N} {Yhat : Fin N → Fin N → ℝ → Pos} {κ A B C K z : ℝ} {S₀ S : Finset (Fin N)}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hok : ∃ M, L.Ok F M)
    (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hB : B ∈ Ioc 0 A) (hC : C ∈ Ioc 0 A) (hK : K ≤ A)
    (hd : arr_TubeData F L b Z κ B S)
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Yhat κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j)
    (hp : ∀ i ∈ S₀, (((S₀.erase i).filter fun k => L.I.near F.E b (Z i) (Z k)).card:ℝ) ≤ C)
    (j : Fin 3) (htest : w2_RepTest F L b Z Yhat κ K S j) :
    charge N/z^2 * ∑ e ∈ w2_rep_set F L b Z Yhat S₀ S κ z,
      L.I.pb F.E b (Z (e 0)) (Z (e 2)) * Tw F L b Z (Icc F.α F.θ) (e j) (e 2) ≤
    13*(1+A)^4*(scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by
  let U := w2_rep_set F L b Z Yhat S₀ S κ z
  let D := 3*(⌈B⌉₊+⌈C⌉₊)^2
  have hn : 2 ≤ N := by have := h.pop; omega
  obtain ⟨_,ho⟩ := hok
  have ht : L.I.InTime F.E.T :=
    ⟨h.start.trans ho.start,ho.order,(ho.suffix.trans ho.stop).trans h.stop,ho.len⟩
  obtain ⟨hh,hh'⟩ := arr_rep_time hn ho
  obtain ⟨O,hO,R,hR,M,hM,hp'⟩ := htest
  have hu (e) (he : e ∈ U) := (Finset.mem_filter.mp he).2
  have heq (e) (he : e ∈ U) := arr_rep_value h hd ht hh (hh'.trans h.short)
    j e (hu e he).2.1 (hu e he).2.2.2.2.2.2
  have hsum := hp' z hz U (fun e he i => hO _ ((hu e he).2.1 i))
    (fun e he => ⟨(hu e he).1,(hu e he).2.2.1,(heq e he).2⟩) D
    (w2_rep_degree F L b Z Yhat S₀ S κ B C z hz hd hAdj hp U (fun e he => (hu e he).2))
  have hcard : (U.card : ℝ) ≤ (N:ℝ)^3 := by
    have hcard' := Finset.card_le_univ U
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hcard'
    exact_mod_cast hcard'
  have hD : (D:ℝ) ≤ 12*(1+A)^2 := by
    have hle : (⌈B⌉₊:ℝ)+(⌈C⌉₊:ℝ) ≤ 2*(1+A) := by
      linarith only [Nat.ceil_lt_add_one hB.1.le,Nat.ceil_lt_add_one hC.1.le,hB.2,hC.2]
    unfold D
    push_cast
    nlinarith only [pow_le_pow_left₀ (by positivity) hle 2]
  rw [Finset.sum_congr (s₂:=U) rfl (fun e he => (heq e he).1.symm)]
  refine (mul_le_mul_of_nonneg_left hsum (by unfold charge; positivity)).trans ?_
  exact arr_rep_scale hn F L hh.le h.env.beta hz.1 hcard (hB.1.le.trans hB.2)
    ⟨hM.1,hM.2.trans hK⟩ ⟨hR.1,hR.2.trans hK⟩ (Nat.cast_nonneg _) hD


end ChaosF.Proofs
