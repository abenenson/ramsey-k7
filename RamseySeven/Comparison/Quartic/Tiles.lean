import RamseySeven.Comparison.Quartic.QuarticCheck

/-! # The part of the four-outcome simplex with both margins in [17/64,47/64]

Divide the scaled margin square at its centre. Above each triangle,
the allowed fourth coordinate ranges between two affine functions.
Split each of the four resulting prisms into three tetrahedra.
-/

noncomputable section
namespace RamseySeven.Poly
open Mark Grid
set_option maxHeartbeats 4000000

def tile0 : Box := ⟨
  lit 32*x₂ + lit 47*x₃ + lit 17*tail,
  lit 32*x₁ + lit 30*tail,
  lit 32*x₁,
  lit 32*x₂ + lit 17*x₃ + lit 17*tail⟩

def tile1 : Box := ⟨
  lit 30*x₂ + lit 47*x₃ + lit 17*tail,
  lit 32*x₁ + lit 17*x₂ + lit 30*tail,
  lit 32*x₁ + lit 17*x₂,
  lit 17*x₃ + lit 17*tail⟩

def tile2 : Box := ⟨
  lit 30*x₂ + lit 17*tail,
  lit 32*x₁ + lit 17*x₂ + lit 47*x₃ + lit 30*tail,
  lit 32*x₁ + lit 17*x₂ + lit 17*x₃,
  lit 17*tail⟩

def tile3 : Box := ⟨
  lit 32*x₂ + lit 17*x₃ + lit 17*tail,
  lit 32*x₁ + lit 30*x₃,
  lit 32*x₁,
  lit 32*x₂ + lit 17*x₃ + lit 47*tail⟩

def tile4 : Box := ⟨
  lit 17*x₃ + lit 17*tail,
  lit 32*x₁ + lit 47*x₂ + lit 30*x₃,
  lit 32*x₁ + lit 17*x₂,
  lit 17*x₃ + lit 47*tail⟩

def tile5 : Box := ⟨
  lit 17*tail,
  lit 32*x₁ + lit 47*x₂ + lit 17*x₃,
  lit 32*x₁ + lit 17*x₂ + lit 17*x₃,
  lit 30*x₃ + lit 47*tail⟩

def tile6 : Box := ⟨
  lit 32*x₂ + lit 17*x₃ + lit 17*tail,
  lit 32*x₁,
  lit 32*x₁ + lit 30*tail,
  lit 32*x₂ + lit 47*x₃ + lit 17*tail⟩

def tile7 : Box := ⟨
  lit 17*x₃ + lit 17*tail,
  lit 32*x₁ + lit 17*x₂,
  lit 32*x₁ + lit 17*x₂ + lit 30*tail,
  lit 30*x₂ + lit 47*x₃ + lit 17*tail⟩

def tile8 : Box := ⟨
  lit 17*tail,
  lit 32*x₁ + lit 17*x₂ + lit 17*x₃,
  lit 32*x₁ + lit 17*x₂ + lit 47*x₃ + lit 30*tail,
  lit 30*x₂ + lit 17*tail⟩

def tile9 : Box := ⟨
  lit 32*x₂ + lit 17*x₃ + lit 47*tail,
  lit 32*x₁,
  lit 32*x₁ + lit 30*x₃,
  lit 32*x₂ + lit 17*x₃ + lit 17*tail⟩

def tile10 : Box := ⟨
  lit 17*x₃ + lit 47*tail,
  lit 32*x₁ + lit 17*x₂,
  lit 32*x₁ + lit 47*x₂ + lit 30*x₃,
  lit 17*x₃ + lit 17*tail⟩

def tile11 : Box := ⟨
  lit 30*x₃ + lit 47*tail,
  lit 32*x₁ + lit 17*x₂ + lit 17*x₃,
  lit 32*x₁ + lit 47*x₂ + lit 17*x₃,
  lit 17*tail⟩

def Within (v : Box) (w : Four) : Prop :=
  ∃ x y z, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ 1-x-y-z ∧ v.rep x y z 64 w

def OnTile (t : Ticket) (j i : Nat) (v : Box) : Prop :=
  ∀ w, Within v w → 0 ≤ deficit t j i w

theorem on_tile {t : Ticket} {j i : Nat} {q : Tetra.Net} {v : Box}
    (eq : agrees t j i 64 v q = true) (pos : Tetra.Good q) : OnTile t j i v := by
  rintro w ⟨x,y,z,hx,hy,hz,hw,h⟩
  exact transfer eq pos (by decide) hx hy hz hw (by simpa only [Int.cast_ofNat] using h)

private theorem sector0 (w : Four) (hw : Plausible w)
    (p : (64*w.y) ≤ (64*w.x)) (q : (64*w.x)+(64*w.y) ≤ 64) :
    Within tile0 w ∨ Within tile1 w ∨ Within tile2 w := by
  obtain ⟨ha,hb,hc,hd,sum,⟨xl,xu⟩,⟨yl,yu⟩⟩ := hw
  let s := (64-(64*w.x)-(64*w.y))/30
  let t := ((64*w.x)-(64*w.y))/30
  let r := 1-s-t
  let u := 64*w.d - (0)
  rcases le_total u (17*t) with l|l
  · refine Or.inr (Or.inr ⟨r,s,t-u/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile2,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  rcases le_total u (17*(s+t)) with m|m
  · refine Or.inr (Or.inl ⟨r,s-(u-17*t)/17,(u-17*t)/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile1,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  refine Or.inl ⟨r-(u-17*(s+t))/32,(u-17*(s+t))/32,s,?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [Box.rep,tile0,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
    repeat' first | apply And.intro | linarith

private theorem sector1 (w : Four) (hw : Plausible w)
    (p : (64*w.y) ≤ (64*w.x)) (q : 64 ≤ (64*w.x)+(64*w.y)) :
    Within tile3 w ∨ Within tile4 w ∨ Within tile5 w := by
  obtain ⟨ha,hb,hc,hd,sum,⟨xl,xu⟩,⟨yl,yu⟩⟩ := hw
  let s := ((64*w.x)-(64*w.y))/30
  let t := ((64*w.x)+(64*w.y)-64)/30
  let r := 1-s-t
  let u := 64*w.d - ((64*w.x)+(64*w.y)-64)
  rcases le_total u (17*t) with l|l
  · refine Or.inr (Or.inr ⟨r,s,t-u/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile5,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  rcases le_total u (17*(s+t)) with m|m
  · refine Or.inr (Or.inl ⟨r,s-(u-17*t)/17,(u-17*t)/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile4,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  refine Or.inl ⟨r-(u-17*(s+t))/32,(u-17*(s+t))/32,s,?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [Box.rep,tile3,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
    repeat' first | apply And.intro | linarith

private theorem sector2 (w : Four) (hw : Plausible w)
    (p : (64*w.x) ≤ (64*w.y)) (q : 64 ≤ (64*w.x)+(64*w.y)) :
    Within tile6 w ∨ Within tile7 w ∨ Within tile8 w := by
  obtain ⟨ha,hb,hc,hd,sum,⟨xl,xu⟩,⟨yl,yu⟩⟩ := hw
  let s := ((64*w.x)+(64*w.y)-64)/30
  let t := ((64*w.y)-(64*w.x))/30
  let r := 1-s-t
  let u := 64*w.d - ((64*w.x)+(64*w.y)-64)
  rcases le_total u (17*t) with l|l
  · refine Or.inr (Or.inr ⟨r,s,t-u/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile8,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  rcases le_total u (17*(s+t)) with m|m
  · refine Or.inr (Or.inl ⟨r,s-(u-17*t)/17,(u-17*t)/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile7,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  refine Or.inl ⟨r-(u-17*(s+t))/32,(u-17*(s+t))/32,s,?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [Box.rep,tile6,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
    repeat' first | apply And.intro | linarith

private theorem sector3 (w : Four) (hw : Plausible w)
    (p : (64*w.x) ≤ (64*w.y)) (q : (64*w.x)+(64*w.y) ≤ 64) :
    Within tile9 w ∨ Within tile10 w ∨ Within tile11 w := by
  obtain ⟨ha,hb,hc,hd,sum,⟨xl,xu⟩,⟨yl,yu⟩⟩ := hw
  let s := ((64*w.y)-(64*w.x))/30
  let t := (64-(64*w.x)-(64*w.y))/30
  let r := 1-s-t
  let u := 64*w.d - (0)
  rcases le_total u (17*t) with l|l
  · refine Or.inr (Or.inr ⟨r,s,t-u/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile11,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  rcases le_total u (17*(s+t)) with m|m
  · refine Or.inr (Or.inl ⟨r,s-(u-17*t)/17,(u-17*t)/17,?_,?_,?_,?_,?_⟩)
    all_goals
      norm_num [Box.rep,tile10,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
      repeat' first | apply And.intro | linarith
  refine Or.inl ⟨r-(u-17*(s+t))/32,(u-17*(s+t))/32,s,?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [Box.rep,tile9,tail,r,s,t,u,Four.x,Four.y,Four.tot] at *
    repeat' first | apply And.intro | linarith

theorem on_tiles {t : Ticket} {j i : Nat}
    (h0 : OnTile t j i tile0)
    (h1 : OnTile t j i tile1)
    (h2 : OnTile t j i tile2)
    (h3 : OnTile t j i tile3)
    (h4 : OnTile t j i tile4)
    (h5 : OnTile t j i tile5)
    (h6 : OnTile t j i tile6)
    (h7 : OnTile t j i tile7)
    (h8 : OnTile t j i tile8)
    (h9 : OnTile t j i tile9)
    (h10 : OnTile t j i tile10)
    (h11 : OnTile t j i tile11)
    : Whole t j i := by
  intro w hw
  rcases le_total (64*w.y) (64*w.x) with p|p <;>
    rcases le_total (64*w.x+64*w.y) 64 with q|q
  · rcases sector0 w hw p q with h|h|h
    · exact h0 w h
    · exact h1 w h
    · exact h2 w h
  · rcases sector1 w hw p q with h|h|h
    · exact h3 w h
    · exact h4 w h
    · exact h5 w h
  · rcases sector3 w hw p q with h|h|h
    · exact h9 w h
    · exact h10 w h
    · exact h11 w h
  · rcases sector2 w hw p q with h|h|h
    · exact h6 w h
    · exact h7 w h
    · exact h8 w h

end RamseySeven.Poly
