module
public import ChaosF.Section4.Proofs.PriceImpulseColour
public import RepulsiveChaos.Infra.Product.P5

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Cardinal bound for lists with no more than d omitted labels. -/
theorem price_lists_card (N d : ℕ) :
    ((univ : Finset (Finset (Fin N))).filter (fun S => S.card≤d)).card≤(2*(N+1))^d := by
  classical
  let G := (univ : Finset (Fin N))
  have he : (univ : Finset (Finset (Fin N)))=G.powerset := by ext S; simp [G]
  rw [he]
  have hsub : G.powerset.filter (fun σ => σ.card≤d) ⊆ (range (d+1)).biUnion (fun i => G.powersetCard i) := by
    intro σ hσ
    rw [mem_filter,Finset.mem_powerset] at hσ
    rw [Finset.mem_biUnion]
    exact ⟨σ.card,mem_range.2 (by omega),mem_powersetCard.2 ⟨hσ.1,rfl⟩⟩
  calc
    _ ≤ ((range (d+1)).biUnion (fun i => G.powersetCard i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i∈range (d+1),(G.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ i∈range (d+1),(N+1)^d := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard,show G.card=N by simp [G]]
      have hi' : i≤d := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hi)
      calc
        _ ≤ N^i := Nat.choose_le_pow _ _
        _ ≤ (N+1)^i := Nat.pow_le_pow_left (by omega) _
        _ ≤ (N+1)^d := Nat.pow_le_pow_right (by omega) hi'
    _ = (d+1)*(N+1)^d := by simp
    _ ≤ 2^d*(N+1)^d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := (mul_pow 2 _ d).symm

/-- Uniformity in all lists with at most d omissions, followed by the
finite-colour Markov estimate. The confidence is explicit and the lemma
can be applied to colour tests of arbitrarily large exponent. -/
theorem price_union_colours {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N d : ℕ) (B : (Fin N → Bool) → Finset (Fin N) → Set α)
    (hB : ∀ c S, MeasurableSet (B c S)) (p ε : ℝ) (hp : 0≤p) (hε : 0<ε)
    (hprob : ∀ c S,S.card≤d → μ (B c S)≤ENNReal.ofReal p) :
    ∃ G : Set α,MeasurableSet G ∧
      μ Gᶜ≤ENNReal.ofReal (((2*(N+1):ℝ)^d)*p/ε) ∧ ∀ z∈G,
        (((univ : Finset (Fin N → Bool)).filter fun c => ∃ S : Finset (Fin N), S.card≤d ∧ z∈B c S).card:ℝ) <
          ε*(2:ℝ)^N := by
  classical
  let P := (univ : Finset (Finset (Fin N))).filter (fun S => S.card≤d)
  let C := fun c => ⋃ S∈P,B c S
  have hCm (c : Fin N → Bool) : MeasurableSet (C c) := P.measurableSet_biUnion fun S _ => hB c S
  have hCp (c : Fin N → Bool) : μ (C c)≤ENNReal.ofReal (((2*(N+1):ℝ)^d)*p) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _S∈P,ENNReal.ofReal p := sum_le_sum fun S hS => hprob c S (mem_filter.mp hS).2
      _ = ENNReal.ofReal ((P.card:ℝ)*p) := by rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast price_lists_card N d) hp)
  let G := {z | ((univ.filter fun c => z∈C c).card:ℝ)<ε*(2:ℝ)^N}
  have he (z : α) (c : Fin N → Bool) : z∈C c ↔ ∃ S : Finset (Fin N),S.card≤d ∧ z∈B c S := by
    simp [C,P]
  have hcount : Measurable (fun z : α => ((univ.filter fun c => z∈C c).card:ℝ)) := by
    have hh : (fun z : α => ((univ.filter fun c => z∈C c).card:ℝ)) =
        fun z => ∑ c : Fin N → Bool,(C c).indicator (fun _ => (1:ℝ)) z := by
      funext z
      simp_rw [indicator_apply]
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hh]
    exact Finset.measurable_sum _ fun c _ => measurable_const.indicator (hCm c)
  refine ⟨G,measurableSet_lt hcount measurable_const,?_,?_⟩
  · have heG : Gᶜ = {z | ε*(Fintype.card (Fin N → Bool):ℝ)≤((univ.filter fun c => z∈C c).card:ℝ)} := by
      ext z
      simp [G,Fintype.card_fun]
    rw [heG]
    exact RepulsiveChaos.bad_colour_fraction_proof μ C hCm _ ε (by positivity) hε hCp
  · intro z hz
    have heF : (univ.filter fun c => z∈C c) = (univ.filter fun c => ∃ S : Finset (Fin N),S.card≤d ∧ z∈B c S) := by ext c; simp [he]
    rwa [←heF]

/-- Averaging good colours and a small exceptional fraction. -/
theorem price_colour_average {ι : Type*} [Fintype ι] [Nonempty ι] (G : Finset ι)
    (F : ι → ℝ) (L P ε : ℝ) (hL : 0≤L) (hP : 0≤P)
    (hgood : ∀ c∉G,F c≤L) (hall : ∀ c,F c≤P) (hsmall : (G.card:ℝ)≤ε*(Fintype.card ι:ℝ)) :
    ((Fintype.card ι:ℝ))⁻¹*∑ c,F c≤L+ε*P := by
  classical
  have hι : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ∑ c,F c≤(Fintype.card ι:ℝ)*L+(G.card:ℝ)*P := by
    rw [←sum_add_sum_compl G]
    calc
      _ ≤ (∑ c∈G,P)+(∑ c∈Gᶜ,L) := add_le_add (sum_le_sum fun c _ => hall c) (sum_le_sum fun c hc => hgood c (mem_compl.mp hc))
      _ = (G.card:ℝ)*P+(Gᶜ.card:ℝ)*L := by simp
      _ ≤ _ := by
        have hcard : (Gᶜ.card:ℝ)≤(Fintype.card ι:ℝ) := by exact_mod_cast card_le_univ Gᶜ
        linarith [mul_le_mul_of_nonneg_right hcard hL]
  refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hι.le)).trans ?_
  have h := mul_le_mul_of_nonneg_right hsmall hP
  calc
    _ ≤ (Fintype.card ι:ℝ)⁻¹*((Fintype.card ι:ℝ)*L+(ε*(Fintype.card ι:ℝ))*P) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (inv_nonneg.mpr hι.le)
    _ = _ := by field_simp
end ChaosF.Proofs
