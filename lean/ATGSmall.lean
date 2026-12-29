import ATGRange

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000

private def atgTriangle (s : Finset ℕ) := (s ×ˢ s).filter fun t => t.1 ≤ t.2

private theorem atgTriangleCount (s : Finset ℕ) :
    2*(atgTriangle s).card = s.card*s.card + s.card := by
  let pairs := s ×ˢ s
  let triangle := atgTriangle s
  let strict := pairs.filter (fun t => ¬ t.1 ≤ t.2)
  let diag := triangle.filter (fun t => t.1 = t.2)
  let off := triangle.filter (fun t => t.1 ≠ t.2)
  have h1 : triangle.card + strict.card = s.card*s.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not _
  have h2 : diag.card + off.card = triangle.card :=
    card_filter_add_card_filter_not _
  have h3 : diag.card = s.card := by
    refine card_bij' (fun x _ => x.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_
    · intro x hx
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · intro x hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,le_rfl⟩,rfl⟩
    · rintro ⟨x,y⟩ h
      exact Prod.ext rfl (mem_filter.mp h).2
    · intros; rfl
  have h4 : off.card = strict.card := by
    refine card_bij' (fun t _ => t.swap) (fun t _ => t.swap) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [off,triangle,atgTriangle,strict,pairs,mem_filter,mem_product,Prod.fst_swap,
        Prod.snd_swap] at h ⊢
      exact ⟨⟨h.1.1.2,h.1.1.1⟩,not_le.mpr (lt_of_le_of_ne h.1.2 h.2)⟩
    · rintro ⟨x,y⟩ h
      simp only [off,triangle,atgTriangle,strict,pairs,mem_filter,mem_product,Prod.fst_swap,
        Prod.snd_swap] at h ⊢
      exact ⟨⟨⟨h.1.2,h.1.1⟩,(lt_of_not_ge h.2).le⟩,(lt_of_not_ge h.2).ne⟩
    · intros; rfl
    · intros; rfl
  change 2*triangle.card = _
  omega

private theorem atgTiny :
    ((atgTriangle (asfPrimes 1582)).filter (fun t => ¬114 < 2*(t.1*t.2))).card = 11 := by
  have eq : (atgTriangle (asfPrimes 1582)).filter (fun t => ¬114 < 2*(t.1*t.2)) =
      (atgTriangle (asfPrimes 20)).filter (fun t => ¬114 < 2*(t.1*t.2)) := by
    ext ⟨p,q⟩
    simp only [atgTriangle,mem_filter,mem_product,asfMem]
    constructor
    · rintro ⟨⟨⟨⟨_,pg,hp⟩,⟨_,qg,hq⟩⟩,le⟩,hi⟩
      have := Nat.mul_le_mul_right q pg
      exact ⟨⟨⟨⟨by omega,pg,hp⟩,⟨by omega,qg,hq⟩⟩,le⟩,hi⟩
    · rintro ⟨⟨⟨⟨u,pg,hp⟩,⟨v,qg,hq⟩⟩,le⟩,hi⟩
      exact ⟨⟨⟨⟨by omega,pg,hp⟩,⟨by omega,qg,hq⟩⟩,le⟩,hi⟩
  rw [eq]
  decide +kernel

private theorem atgArithmetic {x y : ℕ} (total : 2*x = 248*248+248)
    (split : y+11 = x) : y = 30865 := by omega

private theorem atgSmallGen (s : Finset ℕ) (sc : s.card = 248)
    (tiny : ((atgTriangle s).filter (fun t => ¬114 < 2*(t.1*t.2))).card = 11) :
    ((s ×ˢ s).filter (fun t => t.1 ≤ t.2 ∧ 114 < 2*(t.1*t.2))).card = 30865 := by
  have h := atgTriangleCount s
  rw [sc] at h
  have count := card_filter_add_card_filter_not (s:=atgTriangle s)
    (fun t => 114 < 2*(t.1*t.2))
  rw [tiny] at count
  have eq : (s ×ˢ s).filter (fun t => t.1 ≤ t.2 ∧ 114 < 2*(t.1*t.2)) =
      (atgTriangle s).filter (fun t => 114 < 2*(t.1*t.2)) := by
    ext t
    simp only [atgTriangle,mem_filter,and_assoc]
  rw [eq]
  exact atgArithmetic h count

/-- Count unordered pairs with repetition, excluding exactly the eleven
small cases from the independently verified initial segment. -/
theorem atgSmallCard : atgSmall.card = 30865 :=
  atgSmallGen (asfPrimes 1582) atgCount atgTiny

#print axioms atgSmallCard
end Pairing.Work.Growth
