import Mathlib
namespace Cuboid3pqTable
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
abbrev Row := Int × Int × Int
def add (u v : Row) : Row := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def mul (k : Int) (u : Row) : Row := (k*u.1,k*u.2.1,k*u.2.2)
def sub (u v : Row) : Row := add u (mul (-1) v)
def eliminate (f : Row → Int) (r : List Row) : List Row :=
  (r.filter fun u => f u == 0) ++
  (r.filter fun u => f u > 0).flatMap fun u =>
    (r.filter fun v => f v < 0).map fun v =>
      add (mul (-(f v)) u) (mul (f u) v)
def feasible (rows : List Row) : Bool :=
  (eliminate (fun u => u.2.1) (eliminate (fun u => u.2.2) rows)).all
    fun u => u.1 > 0
def lin (e : Row) : Row := (1-e.1,1-e.2.1,1-e.2.2)
def signs : List Int := [-1,1]
def sizePossible (b c w : Row) : Bool :=
  signs.any fun sb => signs.any fun sc => signs.any fun sw =>
    let B := mul sb (lin b)
    let C := mul sc (lin c)
    let W := mul sw (lin w)
    let u := sub W B
    let v := sub W C
    let rows := [B,C,W,u,v,(-4,3,0),(-4,0,3),(0,-1,1)]
    [u,v].any fun z => feasible (sub (1,0,0) (mul 3 z) :: rows)
theorem case_100_000_001 : sizePossible (1, 0, 0) (0, 0, 0) (0, 0, 1) = false := by decide
theorem case_100_000_002 : sizePossible (1, 0, 0) (0, 0, 0) (0, 0, 2) = false := by decide
theorem case_100_000_010 : sizePossible (1, 0, 0) (0, 0, 0) (0, 1, 0) = false := by decide
theorem case_100_000_011 : sizePossible (1, 0, 0) (0, 0, 0) (0, 1, 1) = false := by decide
theorem case_100_000_012 : sizePossible (1, 0, 0) (0, 0, 0) (0, 1, 2) = false := by decide
theorem case_100_000_020 : sizePossible (1, 0, 0) (0, 0, 0) (0, 2, 0) = false := by decide
theorem case_100_000_021 : sizePossible (1, 0, 0) (0, 0, 0) (0, 2, 1) = false := by decide
theorem case_100_000_022 : sizePossible (1, 0, 0) (0, 0, 0) (0, 2, 2) = false := by decide
theorem case_100_001_000 : sizePossible (1, 0, 0) (0, 0, 1) (0, 0, 0) = false := by decide
theorem case_100_001_002 : sizePossible (1, 0, 0) (0, 0, 1) (0, 0, 2) = false := by decide
theorem case_100_001_010 : sizePossible (1, 0, 0) (0, 0, 1) (0, 1, 0) = false := by decide
theorem case_100_001_012 : sizePossible (1, 0, 0) (0, 0, 1) (0, 1, 2) = false := by decide
theorem case_100_001_020 : sizePossible (1, 0, 0) (0, 0, 1) (0, 2, 0) = false := by decide
theorem case_100_001_022 : sizePossible (1, 0, 0) (0, 0, 1) (0, 2, 2) = false := by decide
theorem case_100_002_000 : sizePossible (1, 0, 0) (0, 0, 2) (0, 0, 0) = false := by decide
theorem case_100_002_001 : sizePossible (1, 0, 0) (0, 0, 2) (0, 0, 1) = false := by decide
theorem case_100_002_010 : sizePossible (1, 0, 0) (0, 0, 2) (0, 1, 0) = false := by decide
theorem case_100_002_011 : sizePossible (1, 0, 0) (0, 0, 2) (0, 1, 1) = false := by decide
theorem case_100_002_012 : sizePossible (1, 0, 0) (0, 0, 2) (0, 1, 2) = false := by decide
theorem case_100_002_020 : sizePossible (1, 0, 0) (0, 0, 2) (0, 2, 0) = false := by decide
theorem case_100_002_021 : sizePossible (1, 0, 0) (0, 0, 2) (0, 2, 1) = false := by decide
theorem case_100_002_022 : sizePossible (1, 0, 0) (0, 0, 2) (0, 2, 2) = false := by decide
theorem case_100_010_000 : sizePossible (1, 0, 0) (0, 1, 0) (0, 0, 0) = false := by decide
theorem case_100_010_001 : sizePossible (1, 0, 0) (0, 1, 0) (0, 0, 1) = false := by decide
theorem case_100_010_002 : sizePossible (1, 0, 0) (0, 1, 0) (0, 0, 2) = false := by decide
theorem case_100_010_020 : sizePossible (1, 0, 0) (0, 1, 0) (0, 2, 0) = false := by decide
theorem case_100_010_021 : sizePossible (1, 0, 0) (0, 1, 0) (0, 2, 1) = false := by decide
theorem case_100_010_022 : sizePossible (1, 0, 0) (0, 1, 0) (0, 2, 2) = false := by decide
theorem case_100_011_000 : sizePossible (1, 0, 0) (0, 1, 1) (0, 0, 0) = false := by decide
theorem case_100_011_002 : sizePossible (1, 0, 0) (0, 1, 1) (0, 0, 2) = false := by decide
theorem case_100_011_020 : sizePossible (1, 0, 0) (0, 1, 1) (0, 2, 0) = false := by decide
theorem case_100_011_022 : sizePossible (1, 0, 0) (0, 1, 1) (0, 2, 2) = false := by decide
theorem case_100_012_000 : sizePossible (1, 0, 0) (0, 1, 2) (0, 0, 0) = false := by decide
theorem case_100_012_001 : sizePossible (1, 0, 0) (0, 1, 2) (0, 0, 1) = false := by decide
theorem case_100_012_002 : sizePossible (1, 0, 0) (0, 1, 2) (0, 0, 2) = false := by decide
theorem case_100_012_020 : sizePossible (1, 0, 0) (0, 1, 2) (0, 2, 0) = false := by decide
theorem case_100_012_021 : sizePossible (1, 0, 0) (0, 1, 2) (0, 2, 1) = false := by decide
theorem case_100_012_022 : sizePossible (1, 0, 0) (0, 1, 2) (0, 2, 2) = false := by decide
theorem case_100_020_000 : sizePossible (1, 0, 0) (0, 2, 0) (0, 0, 0) = false := by decide
theorem case_100_020_001 : sizePossible (1, 0, 0) (0, 2, 0) (0, 0, 1) = false := by decide
theorem case_100_020_002 : sizePossible (1, 0, 0) (0, 2, 0) (0, 0, 2) = false := by decide
theorem case_100_020_010 : sizePossible (1, 0, 0) (0, 2, 0) (0, 1, 0) = false := by decide
theorem case_100_020_011 : sizePossible (1, 0, 0) (0, 2, 0) (0, 1, 1) = false := by decide
theorem case_100_020_012 : sizePossible (1, 0, 0) (0, 2, 0) (0, 1, 2) = false := by decide
theorem case_100_020_021 : sizePossible (1, 0, 0) (0, 2, 0) (0, 2, 1) = false := by decide
theorem case_100_020_022 : sizePossible (1, 0, 0) (0, 2, 0) (0, 2, 2) = false := by decide
theorem case_100_021_000 : sizePossible (1, 0, 0) (0, 2, 1) (0, 0, 0) = false := by decide
theorem case_100_021_002 : sizePossible (1, 0, 0) (0, 2, 1) (0, 0, 2) = false := by decide
theorem case_100_021_010 : sizePossible (1, 0, 0) (0, 2, 1) (0, 1, 0) = false := by decide
theorem case_100_021_012 : sizePossible (1, 0, 0) (0, 2, 1) (0, 1, 2) = false := by decide
theorem case_100_021_020 : sizePossible (1, 0, 0) (0, 2, 1) (0, 2, 0) = false := by decide
theorem case_100_021_022 : sizePossible (1, 0, 0) (0, 2, 1) (0, 2, 2) = false := by decide
theorem case_100_022_000 : sizePossible (1, 0, 0) (0, 2, 2) (0, 0, 0) = false := by decide
theorem case_100_022_001 : sizePossible (1, 0, 0) (0, 2, 2) (0, 0, 1) = false := by decide
theorem case_100_022_002 : sizePossible (1, 0, 0) (0, 2, 2) (0, 0, 2) = false := by decide
theorem case_100_022_010 : sizePossible (1, 0, 0) (0, 2, 2) (0, 1, 0) = false := by decide
theorem case_100_022_011 : sizePossible (1, 0, 0) (0, 2, 2) (0, 1, 1) = false := by decide
theorem case_100_022_012 : sizePossible (1, 0, 0) (0, 2, 2) (0, 1, 2) = false := by decide
theorem case_100_022_020 : sizePossible (1, 0, 0) (0, 2, 2) (0, 2, 0) = false := by decide
theorem case_100_022_021 : sizePossible (1, 0, 0) (0, 2, 2) (0, 2, 1) = false := by decide
theorem case_101_000_002 : sizePossible (1, 0, 1) (0, 0, 0) (0, 0, 2) = false := by decide
theorem case_101_000_010 : sizePossible (1, 0, 1) (0, 0, 0) (0, 1, 0) = false := by decide
theorem case_101_000_012 : sizePossible (1, 0, 1) (0, 0, 0) (0, 1, 2) = false := by decide
theorem case_101_000_020 : sizePossible (1, 0, 1) (0, 0, 0) (0, 2, 0) = false := by decide
theorem case_101_000_022 : sizePossible (1, 0, 1) (0, 0, 0) (0, 2, 2) = false := by decide
theorem case_101_002_000 : sizePossible (1, 0, 1) (0, 0, 2) (0, 0, 0) = false := by decide
theorem case_101_002_010 : sizePossible (1, 0, 1) (0, 0, 2) (0, 1, 0) = false := by decide
theorem case_101_002_012 : sizePossible (1, 0, 1) (0, 0, 2) (0, 1, 2) = true := by decide
theorem case_101_002_020 : sizePossible (1, 0, 1) (0, 0, 2) (0, 2, 0) = true := by decide
theorem case_101_002_022 : sizePossible (1, 0, 1) (0, 0, 2) (0, 2, 2) = false := by decide
theorem case_101_010_000 : sizePossible (1, 0, 1) (0, 1, 0) (0, 0, 0) = false := by decide
theorem case_101_010_002 : sizePossible (1, 0, 1) (0, 1, 0) (0, 0, 2) = false := by decide
theorem case_101_010_020 : sizePossible (1, 0, 1) (0, 1, 0) (0, 2, 0) = false := by decide
theorem case_101_010_022 : sizePossible (1, 0, 1) (0, 1, 0) (0, 2, 2) = true := by decide
theorem case_101_012_000 : sizePossible (1, 0, 1) (0, 1, 2) (0, 0, 0) = false := by decide
theorem case_101_012_002 : sizePossible (1, 0, 1) (0, 1, 2) (0, 0, 2) = false := by decide
theorem case_101_012_020 : sizePossible (1, 0, 1) (0, 1, 2) (0, 2, 0) = true := by decide
theorem case_101_012_022 : sizePossible (1, 0, 1) (0, 1, 2) (0, 2, 2) = false := by decide
theorem case_101_020_000 : sizePossible (1, 0, 1) (0, 2, 0) (0, 0, 0) = false := by decide
theorem case_101_020_002 : sizePossible (1, 0, 1) (0, 2, 0) (0, 0, 2) = false := by decide
theorem case_101_020_010 : sizePossible (1, 0, 1) (0, 2, 0) (0, 1, 0) = false := by decide
theorem case_101_020_012 : sizePossible (1, 0, 1) (0, 2, 0) (0, 1, 2) = true := by decide
theorem case_101_020_022 : sizePossible (1, 0, 1) (0, 2, 0) (0, 2, 2) = false := by decide
theorem case_101_022_000 : sizePossible (1, 0, 1) (0, 2, 2) (0, 0, 0) = false := by decide
theorem case_101_022_002 : sizePossible (1, 0, 1) (0, 2, 2) (0, 0, 2) = false := by decide
theorem case_101_022_010 : sizePossible (1, 0, 1) (0, 2, 2) (0, 1, 0) = true := by decide
theorem case_101_022_012 : sizePossible (1, 0, 1) (0, 2, 2) (0, 1, 2) = false := by decide
theorem case_101_022_020 : sizePossible (1, 0, 1) (0, 2, 2) (0, 2, 0) = false := by decide
theorem case_102_000_001 : sizePossible (1, 0, 2) (0, 0, 0) (0, 0, 1) = false := by decide
theorem case_102_000_002 : sizePossible (1, 0, 2) (0, 0, 0) (0, 0, 2) = false := by decide
theorem case_102_000_010 : sizePossible (1, 0, 2) (0, 0, 0) (0, 1, 0) = false := by decide
theorem case_102_000_011 : sizePossible (1, 0, 2) (0, 0, 0) (0, 1, 1) = false := by decide
theorem case_102_000_012 : sizePossible (1, 0, 2) (0, 0, 0) (0, 1, 2) = false := by decide
theorem case_102_000_020 : sizePossible (1, 0, 2) (0, 0, 0) (0, 2, 0) = false := by decide
theorem case_102_000_021 : sizePossible (1, 0, 2) (0, 0, 0) (0, 2, 1) = false := by decide
theorem case_102_000_022 : sizePossible (1, 0, 2) (0, 0, 0) (0, 2, 2) = false := by decide
theorem case_102_001_000 : sizePossible (1, 0, 2) (0, 0, 1) (0, 0, 0) = false := by decide
theorem case_102_001_002 : sizePossible (1, 0, 2) (0, 0, 1) (0, 0, 2) = false := by decide
theorem case_102_001_010 : sizePossible (1, 0, 2) (0, 0, 1) (0, 1, 0) = true := by decide
theorem case_102_001_012 : sizePossible (1, 0, 2) (0, 0, 1) (0, 1, 2) = true := by decide
theorem case_102_001_020 : sizePossible (1, 0, 2) (0, 0, 1) (0, 2, 0) = true := by decide
theorem case_102_001_022 : sizePossible (1, 0, 2) (0, 0, 1) (0, 2, 2) = true := by decide
theorem case_102_002_000 : sizePossible (1, 0, 2) (0, 0, 2) (0, 0, 0) = false := by decide
theorem case_102_002_001 : sizePossible (1, 0, 2) (0, 0, 2) (0, 0, 1) = true := by decide
theorem case_102_002_010 : sizePossible (1, 0, 2) (0, 0, 2) (0, 1, 0) = false := by decide
theorem case_102_002_011 : sizePossible (1, 0, 2) (0, 0, 2) (0, 1, 1) = true := by decide
theorem case_102_002_012 : sizePossible (1, 0, 2) (0, 0, 2) (0, 1, 2) = true := by decide
theorem case_102_002_020 : sizePossible (1, 0, 2) (0, 0, 2) (0, 2, 0) = true := by decide
theorem case_102_002_021 : sizePossible (1, 0, 2) (0, 0, 2) (0, 2, 1) = true := by decide
theorem case_102_002_022 : sizePossible (1, 0, 2) (0, 0, 2) (0, 2, 2) = false := by decide
theorem case_102_010_000 : sizePossible (1, 0, 2) (0, 1, 0) (0, 0, 0) = false := by decide
theorem case_102_010_001 : sizePossible (1, 0, 2) (0, 1, 0) (0, 0, 1) = false := by decide
theorem case_102_010_002 : sizePossible (1, 0, 2) (0, 1, 0) (0, 0, 2) = false := by decide
theorem case_102_010_020 : sizePossible (1, 0, 2) (0, 1, 0) (0, 2, 0) = false := by decide
theorem case_102_010_021 : sizePossible (1, 0, 2) (0, 1, 0) (0, 2, 1) = false := by decide
theorem case_102_010_022 : sizePossible (1, 0, 2) (0, 1, 0) (0, 2, 2) = true := by decide
theorem case_102_011_000 : sizePossible (1, 0, 2) (0, 1, 1) (0, 0, 0) = false := by decide
theorem case_102_011_002 : sizePossible (1, 0, 2) (0, 1, 1) (0, 0, 2) = false := by decide
theorem case_102_011_020 : sizePossible (1, 0, 2) (0, 1, 1) (0, 2, 0) = true := by decide
theorem case_102_011_022 : sizePossible (1, 0, 2) (0, 1, 1) (0, 2, 2) = false := by decide
theorem case_102_012_000 : sizePossible (1, 0, 2) (0, 1, 2) (0, 0, 0) = false := by decide
theorem case_102_012_001 : sizePossible (1, 0, 2) (0, 1, 2) (0, 0, 1) = true := by decide
theorem case_102_012_002 : sizePossible (1, 0, 2) (0, 1, 2) (0, 0, 2) = true := by decide
theorem case_102_012_020 : sizePossible (1, 0, 2) (0, 1, 2) (0, 2, 0) = true := by decide
theorem case_102_012_021 : sizePossible (1, 0, 2) (0, 1, 2) (0, 2, 1) = false := by decide
theorem case_102_012_022 : sizePossible (1, 0, 2) (0, 1, 2) (0, 2, 2) = false := by decide
theorem case_102_020_000 : sizePossible (1, 0, 2) (0, 2, 0) (0, 0, 0) = false := by decide
theorem case_102_020_001 : sizePossible (1, 0, 2) (0, 2, 0) (0, 0, 1) = true := by decide
theorem case_102_020_002 : sizePossible (1, 0, 2) (0, 2, 0) (0, 0, 2) = false := by decide
theorem case_102_020_010 : sizePossible (1, 0, 2) (0, 2, 0) (0, 1, 0) = false := by decide
theorem case_102_020_011 : sizePossible (1, 0, 2) (0, 2, 0) (0, 1, 1) = false := by decide
theorem case_102_020_012 : sizePossible (1, 0, 2) (0, 2, 0) (0, 1, 2) = true := by decide
theorem case_102_020_021 : sizePossible (1, 0, 2) (0, 2, 0) (0, 2, 1) = true := by decide
theorem case_102_020_022 : sizePossible (1, 0, 2) (0, 2, 0) (0, 2, 2) = false := by decide
theorem case_102_021_000 : sizePossible (1, 0, 2) (0, 2, 1) (0, 0, 0) = false := by decide
theorem case_102_021_002 : sizePossible (1, 0, 2) (0, 2, 1) (0, 0, 2) = true := by decide
theorem case_102_021_010 : sizePossible (1, 0, 2) (0, 2, 1) (0, 1, 0) = false := by decide
theorem case_102_021_012 : sizePossible (1, 0, 2) (0, 2, 1) (0, 1, 2) = true := by decide
theorem case_102_021_020 : sizePossible (1, 0, 2) (0, 2, 1) (0, 2, 0) = true := by decide
theorem case_102_021_022 : sizePossible (1, 0, 2) (0, 2, 1) (0, 2, 2) = false := by decide
theorem case_102_022_000 : sizePossible (1, 0, 2) (0, 2, 2) (0, 0, 0) = false := by decide
theorem case_102_022_001 : sizePossible (1, 0, 2) (0, 2, 2) (0, 0, 1) = true := by decide
theorem case_102_022_002 : sizePossible (1, 0, 2) (0, 2, 2) (0, 0, 2) = false := by decide
theorem case_102_022_010 : sizePossible (1, 0, 2) (0, 2, 2) (0, 1, 0) = true := by decide
theorem case_102_022_011 : sizePossible (1, 0, 2) (0, 2, 2) (0, 1, 1) = false := by decide
theorem case_102_022_012 : sizePossible (1, 0, 2) (0, 2, 2) (0, 1, 2) = false := by decide
theorem case_102_022_020 : sizePossible (1, 0, 2) (0, 2, 2) (0, 2, 0) = false := by decide
theorem case_102_022_021 : sizePossible (1, 0, 2) (0, 2, 2) (0, 2, 1) = false := by decide
theorem case_110_000_001 : sizePossible (1, 1, 0) (0, 0, 0) (0, 0, 1) = false := by decide
theorem case_110_000_002 : sizePossible (1, 1, 0) (0, 0, 0) (0, 0, 2) = false := by decide
theorem case_110_000_020 : sizePossible (1, 1, 0) (0, 0, 0) (0, 2, 0) = false := by decide
theorem case_110_000_021 : sizePossible (1, 1, 0) (0, 0, 0) (0, 2, 1) = false := by decide
theorem case_110_000_022 : sizePossible (1, 1, 0) (0, 0, 0) (0, 2, 2) = false := by decide
theorem case_110_001_000 : sizePossible (1, 1, 0) (0, 0, 1) (0, 0, 0) = false := by decide
theorem case_110_001_002 : sizePossible (1, 1, 0) (0, 0, 1) (0, 0, 2) = false := by decide
theorem case_110_001_020 : sizePossible (1, 1, 0) (0, 0, 1) (0, 2, 0) = false := by decide
theorem case_110_001_022 : sizePossible (1, 1, 0) (0, 0, 1) (0, 2, 2) = true := by decide
theorem case_110_002_000 : sizePossible (1, 1, 0) (0, 0, 2) (0, 0, 0) = false := by decide
theorem case_110_002_001 : sizePossible (1, 1, 0) (0, 0, 2) (0, 0, 1) = true := by decide
theorem case_110_002_020 : sizePossible (1, 1, 0) (0, 0, 2) (0, 2, 0) = false := by decide
theorem case_110_002_021 : sizePossible (1, 1, 0) (0, 0, 2) (0, 2, 1) = false := by decide
theorem case_110_002_022 : sizePossible (1, 1, 0) (0, 0, 2) (0, 2, 2) = false := by decide
theorem case_110_020_000 : sizePossible (1, 1, 0) (0, 2, 0) (0, 0, 0) = false := by decide
theorem case_110_020_001 : sizePossible (1, 1, 0) (0, 2, 0) (0, 0, 1) = true := by decide
theorem case_110_020_002 : sizePossible (1, 1, 0) (0, 2, 0) (0, 0, 2) = false := by decide
theorem case_110_020_021 : sizePossible (1, 1, 0) (0, 2, 0) (0, 2, 1) = false := by decide
theorem case_110_020_022 : sizePossible (1, 1, 0) (0, 2, 0) (0, 2, 2) = false := by decide
theorem case_110_021_000 : sizePossible (1, 1, 0) (0, 2, 1) (0, 0, 0) = false := by decide
theorem case_110_021_002 : sizePossible (1, 1, 0) (0, 2, 1) (0, 0, 2) = false := by decide
theorem case_110_021_020 : sizePossible (1, 1, 0) (0, 2, 1) (0, 2, 0) = false := by decide
theorem case_110_021_022 : sizePossible (1, 1, 0) (0, 2, 1) (0, 2, 2) = false := by decide
theorem case_110_022_000 : sizePossible (1, 1, 0) (0, 2, 2) (0, 0, 0) = false := by decide
theorem case_110_022_001 : sizePossible (1, 1, 0) (0, 2, 2) (0, 0, 1) = true := by decide
theorem case_110_022_002 : sizePossible (1, 1, 0) (0, 2, 2) (0, 0, 2) = false := by decide
theorem case_110_022_020 : sizePossible (1, 1, 0) (0, 2, 2) (0, 2, 0) = false := by decide
theorem case_110_022_021 : sizePossible (1, 1, 0) (0, 2, 2) (0, 2, 1) = false := by decide
end Cuboid3pqTable

namespace Cuboid3pqTable

def eval (l x y : ℝ) (r : Row) : ℝ :=
  (r.1 : ℝ) * l + (r.2.1 : ℝ) * x + (r.2.2 : ℝ) * y

theorem eval_add (l x y : ℝ) (u v : Row) :
    eval l x y (add u v) = eval l x y u + eval l x y v := by
  simp [eval, add, Int.cast_add]; ring

theorem eval_mul (l x y : ℝ) (k : ℤ) (u : Row) :
    eval l x y (mul k u) = (k : ℝ) * eval l x y u := by
  simp [eval, mul, Int.cast_mul]; ring

theorem eval_sub (l x y : ℝ) (u v : Row) :
    eval l x y (sub u v) = eval l x y u - eval l x y v := by
  rw [sub, eval_add, eval_mul]
  simp [sub_eq_add_neg]

theorem eliminate_sound (l x y : ℝ) (f : Row → ℤ) (r : List Row)
    (hr : ∀ u ∈ r, 0 < eval l x y u) :
    ∀ u ∈ eliminate f r, 0 < eval l x y u := by
  intro z hz
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap,
    List.mem_map] at hz
  rcases hz with h | ⟨p, ⟨hp, hfp⟩, n, ⟨hn, hfn⟩, rfl⟩
  · exact hr _ h.1
  · have hpc : (0 : ℝ) < f p := by exact_mod_cast (of_decide_eq_true hfp)
    have hnc : (f n : ℝ) < 0 := by exact_mod_cast (of_decide_eq_true hfn)
    rw [eval_add, eval_mul, eval_mul, Int.cast_neg]
    exact add_pos (mul_pos (neg_pos.mpr hnc) (hr _ hp)) (mul_pos hpc (hr _ hn))


theorem eliminate_snd (r : List Row) :
    ∀ u ∈ eliminate (fun u => u.2.1) r, u.2.1 = 0 := by
  intro z hz
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap,
    List.mem_map] at hz
  rcases hz with h | ⟨p, hp, n, hn, rfl⟩
  · simpa using h.2
  · simp [add, mul]; ring

theorem eliminate_thd (r : List Row) :
    ∀ u ∈ eliminate (fun u => u.2.2) r, u.2.2 = 0 := by
  intro z hz
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap,
    List.mem_map] at hz
  rcases hz with h | ⟨p, hp, n, hn, rfl⟩
  · simpa using h.2
  · simp [add, mul]; ring

theorem eliminate_preserve_thd (r : List Row)
    (hr : ∀ u ∈ r, u.2.2 = 0) :
    ∀ u ∈ eliminate (fun u => u.2.1) r, u.2.2 = 0 := by
  intro z hz
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap,
    List.mem_map] at hz
  rcases hz with h | ⟨p, hp, n, hn, rfl⟩
  · exact hr _ h.1
  · simp [add, mul, hr _ hp.1, hr _ hn.1]

theorem feasible_of_eval (l x y : ℝ) (hl : 0 < l) (r : List Row)
    (hr : ∀ u ∈ r, 0 < eval l x y u) : feasible r = true := by
  let s := eliminate (fun u => u.2.2) r
  let t := eliminate (fun u => u.2.1) s
  change t.all _ = true
  rw [List.all_eq_true]
  intro u hu
  have hpos := eliminate_sound l x y _ s (eliminate_sound l x y _ r hr) u hu
  have hX := eliminate_snd s u hu
  have hY := eliminate_preserve_thd s (eliminate_thd r) u hu
  simp only [eval, hX, hY, Int.cast_zero, zero_mul, add_zero] at hpos
  exact decide_eq_true (by exact_mod_cast (pos_of_mul_pos_left hpos hl.le))

theorem choose_sign (l x y : ℝ) (u : Row) (_hu : eval l x y u ≠ 0) :
    ∃ s ∈ signs, eval l x y (mul s u) = |eval l x y u| := by
  by_cases h : 0 ≤ eval l x y u
  · refine ⟨1, by decide, ?_⟩
    simp [eval_mul, abs_of_nonneg h]
  · refine ⟨-1, by decide, ?_⟩
    simp [eval_mul, abs_of_neg (lt_of_not_ge h)]

theorem sizePossible_of_abs {l x y : ℝ} (hl : 0 < l)
    (hx : 4*l < 3*x) (_hy : 4*l < 3*y) (hxy : x < y)
    (b c w : Row)
    (hb : eval l x y (lin b) ≠ 0) (hc : eval l x y (lin c) ≠ 0) (hw : eval l x y (lin w) ≠ 0)
    (hbw : |eval l x y (lin b)| < |eval l x y (lin w)|)
    (hcw : |eval l x y (lin c)| < |eval l x y (lin w)|)
    (hne : 3*(|eval l x y (lin w)| - |eval l x y (lin b)|) < l ∨
           3*(|eval l x y (lin w)| - |eval l x y (lin c)|) < l) :
    sizePossible b c w = true := by
  obtain ⟨sb, hsb, eb⟩ := choose_sign l x y (lin b) hb
  obtain ⟨sc, hsc, ec⟩ := choose_sign l x y (lin c) hc
  obtain ⟨sw, hsw, ew⟩ := choose_sign l x y (lin w) hw
  unfold sizePossible
  rw [List.any_eq_true]
  refine ⟨sb, hsb, ?_⟩
  rw [List.any_eq_true]
  refine ⟨sc, hsc, ?_⟩
  rw [List.any_eq_true]
  refine ⟨sw, hsw, ?_⟩
  rw [List.any_eq_true]
  let B := mul sb (lin b)
  let C := mul sc (lin c)
  let W := mul sw (lin w)
  let u := sub W B
  let v := sub W C
  have eu : eval l x y u = |eval l x y (lin w)| - |eval l x y (lin b)| := by
    change eval l x y (sub W B) = _
    rw [eval_sub, ew, eb]
  have ev : eval l x y v = |eval l x y (lin w)| - |eval l x y (lin c)| := by
    change eval l x y (sub W C) = _
    rw [eval_sub, ew, ec]
  have common : ∀ z ∈ [B,C,W,u,v,(-4,3,0),(-4,0,3),(0,-1,1)],
      0 < eval l x y z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eb]; exact abs_pos.mpr hb
    · rw [ec]; exact abs_pos.mpr hc
    · rw [ew]; exact abs_pos.mpr hw
    · rw [eu]; exact sub_pos.mpr hbw
    · rw [ev]; exact sub_pos.mpr hcw
    · norm_num [eval]; linarith
    · norm_num [eval]; linarith
    · norm_num [eval]; linarith
  have extend (z : Row) (hz : 3*eval l x y z < l) :
      feasible (sub (1,0,0) (mul 3 z) :: [B,C,W,u,v,(-4,3,0),(-4,0,3),(0,-1,1)]) = true := by
    apply feasible_of_eval l x y hl
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · rw [eval_sub, eval_mul]
      norm_num [eval]
      exact hz
    · exact common _ h
  rcases hne with h | h
  · exact ⟨u, by simp [u, W, B], extend u (by rwa [eu])⟩
  · exact ⟨v, by simp [v, W, C], extend v (by rwa [ev])⟩

end Cuboid3pqTable

namespace Cuboid3pqTable
open Real

noncomputable def hypgap (x : ℝ) : ℝ := exp x - exp (-x)

theorem hypgap_mono : StrictMono hypgap := by
  intro x y h
  have h₁ := Real.exp_lt_exp.mpr h
  have h₂ := Real.exp_lt_exp.mpr (neg_lt_neg h)
  unfold hypgap
  linarith

theorem hypgap_pos {x : ℝ} (h : 0 < x) : 0 < hypgap x := by
  have hn : -x < x := by linarith
  exact sub_pos.mpr (Real.exp_lt_exp.mpr hn)

theorem hypgap_ratio {x y : ℝ} (h : x < y) :
    hypgap x < exp (x-y) * hypgap y := by
  unfold hypgap
  have h₀ : exp (x-y) * exp y = exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h₁ : exp (x-y) * exp (-y) < exp (-x) := by
    rw [← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  rw [mul_sub, h₀]
  linarith

theorem third_log3_square : 2 * (exp (-(log 3)/3))^2 < 1 := by
  let k := exp (-(log 3)/3)
  change 2*k^2 < 1
  have hk : 0 < k := Real.exp_pos _
  have hc : k^3 = 1/3 := by
    dsimp [k]
    rw [← Real.exp_nat_mul]
    rw [show (3:ℕ) * (-(log 3)/3) = -(log 3) by push_cast; ring]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<3)]
    norm_num
  have hh : (2*k^2)^3 = 8/9 := by
    calc
      (2*k^2)^3 = 8*(k^3)^2 := by ring
      _ = 8/9 := by rw [hc]; norm_num
  by_contra! h
  have := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) h 3
  rw [hh] at this
  norm_num at this

theorem hypgap_near {u v w : ℝ} (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (he : hypgap u ^ 2 + hypgap v ^ 2 = hypgap w ^ 2) :
    u < w ∧ v < w ∧ (3*(w-u) < log 3 ∨ 3*(w-v) < log 3) := by
  have pu := hypgap_pos hu
  have pv := hypgap_pos hv
  have pw := hypgap_pos hw
  have huv : hypgap u < hypgap w ∧ hypgap v < hypgap w := by
    constructor
    · by_contra! h
      have h₁ := mul_nonneg (sub_nonneg.mpr h) (add_nonneg pu.le pw.le)
      nlinarith [sq_pos_of_pos pv]
    · by_contra! h
      have h₁ := mul_nonneg (sub_nonneg.mpr h) (add_nonneg pv.le pw.le)
      nlinarith [sq_pos_of_pos pu]
  have huw := hypgap_mono.lt_iff_lt.mp huv.1
  have hvw := hypgap_mono.lt_iff_lt.mp huv.2
  refine ⟨huw,hvw,?_⟩
  by_contra! h
  let k := exp (-(log 3)/3)
  have hk : 0 < k := Real.exp_pos _
  have hru : hypgap u < k*hypgap w :=
    (hypgap_ratio huw).trans_le (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [h.1])) pw.le)
  have hrv : hypgap v < k*hypgap w :=
    (hypgap_ratio hvw).trans_le (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [h.2])) pw.le)
  have us := (sq_lt_sq₀ pu.le (mul_pos hk pw).le).mpr hru
  have vs := (sq_lt_sq₀ pv.le (mul_pos hk pw).le).mpr hrv
  have kz : 2*k^2 < 1 := third_log3_square
  have zz := mul_pos (sub_pos.mpr kz) (sq_pos_of_pos pw)
  nlinarith

theorem gap_to_hypgap {a d e : ℝ} (ha : 0<a) (hd : 0<d) (_he : 0<e)
    (hp : d*e=a^2) : |e-d| = a*hypgap |log a-log d| := by
  have hm : a * exp (log a-log d) = e := by
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hd]
    field_simp [hd.ne']
    nlinarith [hp]
  have hn : a * exp (-(log a-log d)) = d := by
    rw [show -(log a-log d) = log d-log a by ring, Real.exp_sub,
      Real.exp_log hd, Real.exp_log ha]
    field_simp
  by_cases h : 0 ≤ log a-log d
  · rw [abs_of_nonneg h, hypgap, mul_sub, hm, hn]
    rw [abs_of_nonneg]
    have := Real.exp_le_exp.mpr (show -(log a-log d) ≤ log a-log d by linarith)
    have hle := mul_le_mul_of_nonneg_left this ha.le
    rw [hn,hm] at hle
    linarith
  · have h' := lt_of_not_ge h
    rw [abs_of_neg h', hypgap, neg_neg, mul_sub, hn, hm, abs_of_nonpos]
    have := Real.exp_le_exp.mpr (show log a-log d ≤ -(log a-log d) by linarith)
    have hle := mul_le_mul_of_nonneg_left this ha.le
    rw [hm,hn] at hle
    linarith
    have t := Real.exp_le_exp.mpr (show log a-log d ≤ -(log a-log d) by linarith)
    have tt := mul_le_mul_of_nonneg_left t ha.le
    rw [hm,hn] at tt
    linarith

end Cuboid3pqTable

namespace Cuboid3pqTable
open Real

def rowOf (i j k : ℕ) : Row := (i,j,k)

theorem eval_label {p q : ℝ} (hp : 0<p) (hq : 0<q) (i j k : ℕ) :
    eval (log 3) (log p) (log q) (lin (rowOf i j k)) =
    log (3*p*q) - log ((3:ℝ)^i*p^j*q^k) := by
  rw [Real.log_mul (by positivity : (3*p:ℝ) ≠ 0) hq.ne',
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hp.ne',
      Real.log_mul (by positivity : ((3:ℝ)^i*p^j) ≠ 0) (pow_ne_zero _ hq.ne'),
      Real.log_mul (by positivity : ((3:ℝ)^i) ≠ 0) (pow_ne_zero _ hp.ne')]
  simp only [Real.log_pow, eval, lin, rowOf, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  ring

structure RealLabelGap (p q z : ℝ) (i j k : ℕ) : Prop where
  hi : i ≤ 2
  hj : j ≤ 2
  hk : k ≤ 2
  hz : 0 < z
  gap : 2*z = |(3:ℝ)^(2-i)*p^(2-j)*q^(2-k) - (3:ℝ)^i*p^j*q^k|

theorem label_gap_hyp {p q z : ℝ} (hp : 0<p) (hq : 0<q) {i j k : ℕ}
    (h : RealLabelGap p q z i j k) :
    2*z = (3*p*q)*hypgap |eval (log 3) (log p) (log q) (lin (rowOf i j k))| := by
  rw [eval_label hp hq, h.gap]
  apply gap_to_hypgap
  · positivity
  · positivity
  · positivity
  · calc
      (3:ℝ)^i*p^j*q^k * (3^(2-i)*p^(2-j)*q^(2-k)) =
          (3^i*3^(2-i))*(p^j*p^(2-j))*(q^k*q^(2-k)) := by ring
      _ = (3*p*q)^2 := by
        rw [← pow_add, ← pow_add, ← pow_add,
            Nat.add_sub_of_le h.hi, Nat.add_sub_of_le h.hj, Nat.add_sub_of_le h.hk]
        ring

theorem log_label_ne {p q z : ℝ} (hp : 0<p) (hq : 0<q) {i j k : ℕ}
    (h : RealLabelGap p q z i j k) :
    eval (log 3) (log p) (log q) (lin (rowOf i j k)) ≠ 0 := by
  intro h0
  have h1 := label_gap_hyp hp hq h
  simp [h0, hypgap] at h1
  have := h.hz
  linarith

theorem size_table_of_real_gaps {p q b c w : ℝ} (hp : 5 ≤ p) (hq : p<q)
    {bi bj bk ci cj ck wi wj wk : ℕ}
    (B : RealLabelGap p q b bi bj bk) (C : RealLabelGap p q c ci cj ck)
    (W : RealLabelGap p q w wi wj wk) (hpy : b^2+c^2=w^2) :
    sizePossible (rowOf bi bj bk) (rowOf ci cj ck) (rowOf wi wj wk) = true := by
  have P : 0<p := by linarith
  have Q : 0<q := P.trans hq
  have aP : 0<3*p*q := by positivity
  have hl : 0<log 3 := Real.log_pos (by norm_num)
  have hx : 4*log 3 < 3*log p := by
    have h₀ : (3:ℝ)^4 < p^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) hp 3]
    have h₁ := Real.strictMonoOn_log (show (3:ℝ)^4 ∈ Set.Ioi 0 by exact (by positivity : (0:ℝ)<(3:ℝ)^4))
      (show p^3 ∈ Set.Ioi 0 by exact (by positivity : (0:ℝ)<p^3)) h₀
    simpa [Real.log_pow] using h₁
  have hxy : log p < log q := Real.strictMonoOn_log P Q hq
  have hy : 4*log 3 < 3*log q := by linarith
  let u := |eval (log 3) (log p) (log q) (lin (rowOf bi bj bk))|
  let v := |eval (log 3) (log p) (log q) (lin (rowOf ci cj ck))|
  let z := |eval (log 3) (log p) (log q) (lin (rowOf wi wj wk))|
  have hb := log_label_ne P Q B
  have hc := log_label_ne P Q C
  have hw := log_label_ne P Q W
  have hu : 2*b = 3*p*q*hypgap u := label_gap_hyp P Q B
  have hv : 2*c = 3*p*q*hypgap v := label_gap_hyp P Q C
  have hz : 2*w = 3*p*q*hypgap z := label_gap_hyp P Q W
  have hmul : (3*p*q)^2 * (hypgap u^2+hypgap v^2) = (3*p*q)^2*hypgap z^2 := by
    calc
      _ = (3*p*q*hypgap u)^2 + (3*p*q*hypgap v)^2 := by ring
      _ = (3*p*q*hypgap z)^2 := by rw [← hu, ← hv, ← hz]; nlinarith [hpy]
      _ = _ := by ring
  have he := mul_left_cancel₀ (pow_ne_zero 2 aP.ne') hmul
  obtain ⟨hbw,hcw,hnear⟩ := hypgap_near (abs_pos.mpr hb) (abs_pos.mpr hc) (abs_pos.mpr hw) he
  exact sizePossible_of_abs hl hx hy hxy _ _ _ hb hc hw hbw hcw hnear

end Cuboid3pqTable

namespace Cuboid3pqTable

def rowAt (n : ℕ) : Row := rowOf (n/9) (n/3%3) (n%3)
def natAt (n : ℕ) : ℕ × ℕ × ℕ := (n/9,n/3%3,n%3)

def AdmissibleCodes (b c w : ℕ) : Prop :=
  c ≠ w ∧
  (¬ (b/3%3 = 1 ∧ c/3%3 = 1)) ∧
  (¬ (b/3%3 = 1 ∧ w/3%3 = 1)) ∧
  (¬ (c/3%3 = 1 ∧ w/3%3 = 1)) ∧
  (¬ (b%3 = 1 ∧ c%3 = 1)) ∧
  (¬ (b%3 = 1 ∧ w%3 = 1)) ∧
  (¬ (c%3 = 1 ∧ w%3 = 1))

def survivors : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((1,0,1),(0,0,2),(0,1,2)),
   ((1,0,1),(0,0,2),(0,2,0)),
   ((1,0,1),(0,1,0),(0,2,2)),
   ((1,0,1),(0,1,2),(0,2,0)),
   ((1,0,1),(0,2,0),(0,1,2)),
   ((1,0,1),(0,2,2),(0,1,0)),
   ((1,0,2),(0,0,1),(0,1,0)),
   ((1,0,2),(0,0,1),(0,1,2)),
   ((1,0,2),(0,0,1),(0,2,0)),
   ((1,0,2),(0,0,1),(0,2,2)),
   ((1,0,2),(0,0,2),(0,0,1)),
   ((1,0,2),(0,0,2),(0,1,1)),
   ((1,0,2),(0,0,2),(0,1,2)),
   ((1,0,2),(0,0,2),(0,2,0)),
   ((1,0,2),(0,0,2),(0,2,1)),
   ((1,0,2),(0,1,0),(0,2,2)),
   ((1,0,2),(0,1,1),(0,2,0)),
   ((1,0,2),(0,1,2),(0,0,1)),
   ((1,0,2),(0,1,2),(0,0,2)),
   ((1,0,2),(0,1,2),(0,2,0)),
   ((1,0,2),(0,2,0),(0,0,1)),
   ((1,0,2),(0,2,0),(0,1,2)),
   ((1,0,2),(0,2,0),(0,2,1)),
   ((1,0,2),(0,2,1),(0,0,2)),
   ((1,0,2),(0,2,1),(0,1,2)),
   ((1,0,2),(0,2,1),(0,2,0)),
   ((1,0,2),(0,2,2),(0,0,1)),
   ((1,0,2),(0,2,2),(0,1,0)),
   ((1,1,0),(0,0,1),(0,2,2)),
   ((1,1,0),(0,0,2),(0,0,1)),
   ((1,1,0),(0,2,0),(0,0,1)),
   ((1,1,0),(0,2,2),(0,0,1))]

set_option maxHeartbeats 0 in
theorem tableCoverage (b c w : ℕ)
    (hb0 : 9 ≤ b) (hb1 : b < 13) (hc : c<9) (hw : w<9) :
    AdmissibleCodes b c w → sizePossible (rowAt b) (rowAt c) (rowAt w) = true →
    (natAt b,natAt c,natAt w) ∈ survivors := by
  interval_cases b <;> interval_cases c <;> interval_cases w <;>
    unfold AdmissibleCodes <;> decide

end Cuboid3pqTable


namespace Cuboid3pqExtract

abbrev Label := ℕ × ℕ × ℕ

def code (e : Label) := 9*e.1 + 3*e.2.1 + e.2.2
def legal (e : Label) : Prop := e.1 ≤ 2 ∧ e.2.1 ≤ 2 ∧ e.2.2 ≤ 2
def comp (e : Label) : Label := (2-e.1,2-e.2.1,2-e.2.2)
def divisor (p q : ℕ) (e : Label) := 3^e.1*p^e.2.1*q^e.2.2
def gap (p q x : ℕ) (e : Label) : Prop :=
  divisor p q e + 2*x = divisor p q (comp e) ∨
  divisor p q (comp e) + 2*x = divisor p q e

theorem divisor_exponents {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q) (hd : d ∣ (3*p*q)^2) :
    ∃ e : Label, legal e ∧ d = divisor p q e := by
  have c₁ : Nat.Coprime (3^2) (p^2) :=
    ((Nat.coprime_primes (by decide : Nat.Prime 3) hp).2 (by omega)).pow 2 2
  have c₂ : Nat.Coprime (3^2*p^2) (q^2) :=
    (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).2 (by omega)).pow 2 2).mul_left
      (((Nat.coprime_primes hp hq).2 (by omega)).pow 2 2)
  have hd' : d ∣ 3^2*p^2*q^2 := by convert hd using 1; ring
  have houter := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime c₂).2 hd'
  have hinner := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime c₁).2
    (Nat.gcd_dvd_right d (3^2*p^2))
  obtain ⟨i,hi,hie⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).1
    (Nat.gcd_dvd_right (d.gcd (3^2*p^2)) (3^2))
  obtain ⟨j,hj,hje⟩ := (Nat.dvd_prime_pow hp).1
    (Nat.gcd_dvd_right (d.gcd (3^2*p^2)) (p^2))
  obtain ⟨k,hk,hke⟩ := (Nat.dvd_prime_pow hq).1 (Nat.gcd_dvd_right d (q^2))
  refine ⟨(i,j,k),⟨hi,hj,hk⟩,?_⟩
  rw [hie,hje] at hinner
  rw [← houter,← hinner,hke]
  rfl

theorem comp_comp {e : Label} (he : legal e) : comp (comp e) = e := by
  rcases e with ⟨i,j,k⟩
  change i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2 at he
  rcases he with ⟨hi,hj,hk⟩
  change (2-(2-i),2-(2-j),2-(2-k)) = (i,j,k)
  congr 2 <;> omega

theorem comp_legal {e : Label} : legal (comp e) := by
  change 2-e.1 ≤ 2 ∧ 2-e.2.1 ≤ 2 ∧ 2-e.2.2 ≤ 2
  omega

theorem product_comp {p q : ℕ} {e : Label} (he : legal e) :
    divisor p q e * divisor p q (comp e) = (3*p*q)^2 := by
  rcases e with ⟨i,j,k⟩
  change i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2 at he
  obtain ⟨hi,hj,hk⟩ := he
  change (3^i*p^j*q^k)*(3^(2-i)*p^(2-j)*q^(2-k)) = (3*p*q)^2
  calc
    _ = (3^i*3^(2-i))*(p^j*p^(2-j))*(q^k*q^(2-k)) := by ring
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add, show i+(2-i)=2 by omega,
        show j+(2-j)=2 by omega,show k+(2-k)=2 by omega]
      ring

theorem gap_of_square {p q x h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q) (hx : 0 < x)
    (hs : (3*p*q)^2+x^2 = h^2) :
    ∃ e : Label, legal e ∧ code e < 13 ∧ gap p q x e := by
  have hxh : x < h := by nlinarith [sq_pos_of_pos (show 0 < 3*p*q from Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos)]
  let d := h-x
  let t := h+x
  have hd : 0 < d := by dsimp [d]; omega
  have hh : d+x=h := by dsimp [d]; omega
  have hprod : d*t = (3*p*q)^2 := by
    dsimp [t]
    nlinarith [congrArg (fun z : ℕ => d*z) hh, congrArg (fun z : ℕ => h*z) hh,
      congrArg (fun z : ℕ => x*z) hh]
  obtain ⟨e,he,hed⟩ := divisor_exponents hp hq h3p hpq
    (show d ∣ (3*p*q)^2 from ⟨t,hprod.symm⟩)
  have ht : t = divisor p q (comp e) := by
    apply Nat.mul_left_cancel hd
    rw [hprod,hed,product_comp he]
  have hg : gap p q x e := Or.inl (by rw [← hed,← ht]; dsimp [t]; omega)
  have hc : code e ≠ 13 := by
    intro H
    rcases e with ⟨i,j,k⟩
    change i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2 at he
    rcases he with ⟨hi,hj,hk⟩
    change 9*i+3*j+k=13 at H
    have : (i,j,k)=(1,1,1) := by congr 2 <;> omega
    rw [this] at hg
    simp [gap,comp,divisor] at hg
    omega
  by_cases H : code e < 13
  · exact ⟨e,he,H,hg⟩
  · refine ⟨comp e,comp_legal,?_ ,?_⟩
    · rcases e with ⟨i,j,k⟩
      change i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2 at he
      rcases he with ⟨hi,hj,hk⟩
      change 9*(2-i)+3*(2-j)+(2-k)<13
      change ¬ (9*i+3*j+k<13) at H
      change 9*i+3*j+k≠13 at hc
      omega
    · rw [gap,comp_comp he]
      exact hg.symm


theorem prime_dvd_pow_iff {p r i : ℕ} (hp : p.Prime) :
    p ∣ r^i ↔ p ∣ r ∧ i ≠ 0 := by
  constructor
  · intro h
    refine ⟨hp.dvd_of_dvd_pow h, ?_⟩
    rintro rfl
    exact hp.ne_one (by simpa using h)
  · rintro ⟨hd,hi⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact dvd_trans hd (by rw [pow_succ]; exact Nat.dvd_mul_left _ _)

theorem gap_dvd_of_pattern {r x a b i : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (hi : i ≤ 2) (ha : r ∣ a ↔ i ≠ 0) (hb : r ∣ b ↔ 2-i ≠ 0)
    (hg : a+2*x=b ∨ b+2*x=a) : r ∣ x ↔ i=1 := by
  have hn2 : ¬r ∣ 2 := by
    simpa [Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)] using h2
  have hab : r ∣ 2*x ↔ r ∣ x := by rw [hr.dvd_mul]; simp [hn2]
  rcases hg with hg|hg
  · by_cases H : r ∣ a
    · rw [← hab,Nat.dvd_add_iff_right H,hg,hb]
      have := ha.mp H
      omega
    · have H' : r ∣ b := hb.mpr (by have := mt ha.mpr H; omega)
      have Hx : ¬r ∣ x := by
        intro hx
        exact H (by rw [Nat.dvd_add_iff_left (hab.mpr hx),hg]; exact H')
      have : i = 0 := by have := mt ha.mpr H; omega
      simp [Hx,this]
  · by_cases H : r ∣ b
    · rw [← hab,Nat.dvd_add_iff_right H,hg,ha]
      have := hb.mp H
      omega
    · have H' : r ∣ a := ha.mpr (by have := mt hb.mpr H; omega)
      have Hx : ¬r ∣ x := by
        intro hx
        exact H (by rw [Nat.dvd_add_iff_left (hab.mpr hx),hg]; exact H')
      have : i = 2 := by have := mt hb.mpr H; omega
      simp [Hx,this]

theorem gap_prime_divisibility {p q x : ℕ} {e : Label} (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q) (he : legal e) (hg : gap p q x e) :
    ((3 ∣ x) ↔ e.1=1) ∧ ((p ∣ x) ↔ e.2.1=1) ∧ ((q ∣ x) ↔ e.2.2=1) := by
  have h3 : Nat.Prime 3 := by decide
  have h3p' : ¬ 3 ∣ p := by rw [Nat.prime_dvd_prime_iff_eq h3 hp]; omega
  have h3q' : ¬ 3 ∣ q := by rw [Nat.prime_dvd_prime_iff_eq h3 hq]; omega
  have hp3' : ¬ p ∣ 3 := by rw [Nat.prime_dvd_prime_iff_eq hp h3]; omega
  have hpq' : ¬ p ∣ q := by rw [Nat.prime_dvd_prime_iff_eq hp hq]; omega
  have hq3' : ¬ q ∣ 3 := by rw [Nat.prime_dvd_prime_iff_eq hq h3]; omega
  have hqp' : ¬ q ∣ p := by rw [Nat.prime_dvd_prime_iff_eq hq hp]; omega
  have d3 (e : Label) : 3 ∣ divisor p q e ↔ e.1 ≠ 0 := by
    simp only [divisor,h3.dvd_mul,prime_dvd_pow_iff h3,dvd_refl,true_and,h3p',h3q',false_and,or_false]
  have dp (e : Label) : p ∣ divisor p q e ↔ e.2.1 ≠ 0 := by
    simp only [divisor,hp.dvd_mul,prime_dvd_pow_iff hp,dvd_refl,true_and,hp3',hpq',false_and,false_or,or_false]
  have dq (e : Label) : q ∣ divisor p q e ↔ e.2.2 ≠ 0 := by
    simp only [divisor,hq.dvd_mul,prime_dvd_pow_iff hq,dvd_refl,true_and,hq3',hqp',false_and,false_or]
  exact ⟨gap_dvd_of_pattern h3 (by decide) he.1 (d3 e) (d3 (comp e)) hg,
    gap_dvd_of_pattern hp (by omega) he.2.1 (dp e) (dp (comp e)) hg,
    gap_dvd_of_pattern hq (by omega) he.2.2 (dq e) (dq (comp e)) hg⟩

/-- The standard primitive cuboid equations, after fixing the first edge. -/
structure PrimitiveCuboid (a b c : ℕ) : Prop where
  b_pos : 0 < b
  c_pos : 0 < c
  primitive : Nat.gcd a (Nat.gcd b c) = 1
  face_ab : IsSquare (a^2+b^2)
  face_ac : IsSquare (a^2+c^2)
  face_bc : IsSquare (b^2+c^2)
  space : IsSquare (a^2+b^2+c^2)

theorem PrimitiveCuboid.swap {a b c : ℕ} (h : PrimitiveCuboid a b c) :
    PrimitiveCuboid a c b := by
  refine ⟨h.c_pos,h.b_pos,?_,h.face_ac,h.face_ab,?_,?_⟩
  · simpa only [Nat.gcd_comm c b] using h.primitive
  · simpa only [add_comm (b^2) (c^2)] using h.face_bc
  · simpa [add_assoc,add_comm (b^2) (c^2)] using h.space

theorem prime_val_support {r a b c w : ℕ} (hr : r.Prime) (hra : r ∣ a)
    (hprim : Nat.gcd a (Nat.gcd b c)=1) (heq : b^2+c^2=w^2) :
    ¬(r ∣ b ∧ r ∣ c) ∧ ¬(r ∣ b ∧ r ∣ w) ∧ ¬(r ∣ c ∧ r ∣ w) := by
  have H : ¬(r ∣ b ∧ r ∣ c) := by
    rintro ⟨hb,hc⟩
    have hx := Nat.dvd_gcd hra (Nat.dvd_gcd hb hc)
    rw [hprim] at hx
    exact hr.ne_one (by simpa using hx)
  refine ⟨H,?_,?_⟩
  · rintro ⟨hb,hw⟩
    apply H
    refine ⟨hb,hr.dvd_of_dvd_pow (n := 2) ?_⟩
    exact (Nat.dvd_add_iff_right (dvd_pow hb (by decide : 2 ≠ 0))).mpr
      (by rw [heq]; exact dvd_pow hw (by decide))
  · rintro ⟨hc,hw⟩
    apply H
    refine ⟨hr.dvd_of_dvd_pow (n := 2) ?_,hc⟩
    exact (Nat.dvd_add_iff_left (dvd_pow hc (by decide : 2 ≠ 0))).mpr
      (by rw [heq]; exact dvd_pow hw (by decide))

theorem three_dvd_one {b c w : ℕ} (he : b^2+c^2=w^2) :
    3 ∣ b ∨ 3 ∣ c := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  by_contra! H
  have h := congrArg (fun t : ℕ => t % 3) he
  change (b^2+c^2)%3 = w^2%3 at h
  have h' : (((b%3)^2 + (c%3)^2)%3) = (w%3)^2%3 := by
    rw [Nat.add_mod,← Nat.pow_mod,← Nat.pow_mod,← Nat.add_mod,← Nat.pow_mod]
    exact h
  clear h
  have h := h'
  generalize hB : b % 3 = B at h H
  generalize hC : c % 3 = C at h H
  generalize hW : w % 3 = W at h
  have hB' : B < 3 := hB ▸ Nat.mod_lt _ (by decide)
  have hC' : C < 3 := hC ▸ Nat.mod_lt _ (by decide)
  have hW' : W < 3 := hW ▸ Nat.mod_lt _ (by decide)
  interval_cases B <;> interval_cases C <;> interval_cases W <;> omega

structure TableInput (p q b c w : ℕ) where
  B : Label
  C : Label
  W : Label
  hB : legal B
  hC : legal C
  hW : legal W
  codeBLo : 9 ≤ code B
  codeBHi : code B < 13
  codeCHi : code C < 9
  codeWHi : code W < 9
  neCW : C ≠ W
  bPos : 0 < b
  cPos : 0 < c
  wPos : 0 < w
  hbc : b^2+c^2=w^2
  gapB : gap p q b B
  gapC : gap p q c C
  gapW : gap p q w W
  support : ∀ k : Fin 2,
    let f := fun e : Label => if k=0 then e.2.1 else e.2.2
    ¬(f B=1 ∧ f C=1) ∧ ¬(f B=1 ∧ f W=1) ∧ ¬(f C=1 ∧ f W=1)

theorem inputs_of_three_dvd {p q b c w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 < p) (hpq : p < q) (h : PrimitiveCuboid (3*p*q) b c)
    (hb : 3 ∣ b) (hw : b^2+c^2=w^2) : Nonempty (TableInput p q b c w) := by
  have ppos := hp.pos
  have qpos := hq.pos
  have h3 : Nat.Prime 3 := by decide
  have ha3 : 3 ∣ 3*p*q := dvd_trans (Nat.dvd_mul_right 3 p) (Nat.dvd_mul_right _ q)
  have hap : p ∣ 3*p*q := dvd_trans (Nat.dvd_mul_left p 3) (Nat.dvd_mul_right _ q)
  have haq : q ∣ 3*p*q := Nat.dvd_mul_left _ _
  obtain ⟨h3bc,h3bw,_⟩ := prime_val_support h3 ha3 h.primitive hw
  obtain ⟨r,hr⟩ := h.face_ab
  obtain ⟨s,hs⟩ := h.face_ac
  obtain ⟨t,ht⟩ := h.space
  rw [← pow_two] at hr hs ht
  have hwp : 0 < w := by nlinarith [sq_pos_of_pos h.b_pos]
  have htw : (3*p*q)^2+w^2=t^2 := by rw [← hw, ← add_assoc]; exact ht
  obtain ⟨B,hBL,hBR,hBG⟩ := gap_of_square hp hq h3p hpq h.b_pos hr
  obtain ⟨C,hCL,hCR,hCG⟩ := gap_of_square hp hq h3p hpq h.c_pos hs
  obtain ⟨W,hWL,hWR,hWG⟩ := gap_of_square hp hq h3p hpq hwp htw
  have hB := gap_prime_divisibility hp hq h3p hpq hBL hBG
  have hC := gap_prime_divisibility hp hq h3p hpq hCL hCG
  have hW := gap_prime_divisibility hp hq h3p hpq hWL hWG
  have hc3 : ¬3 ∣ c := fun hc => h3bc ⟨hb,hc⟩
  have hw3 : ¬3 ∣ w := fun hd => h3bw ⟨hb,hd⟩
  have hbi := hB.1.mp hb
  have hci := mt hC.1.mpr hc3
  have hwi := mt hW.1.mpr hw3
  have c0 : C.1=0 := by
    unfold code at hCR
    omega
  have w0 : W.1=0 := by
    unfold code at hWR
    omega
  have hC9 : code C < 9 := by
    obtain ⟨a,d,g⟩ := hCL
    unfold code
    omega
  have hW9 : code W < 9 := by
    obtain ⟨a,d,g⟩ := hWL
    unfold code
    omega
  have hn : C ≠ W := by
    rintro rfl
    have hcw : c < w := by nlinarith [sq_pos_of_pos h.b_pos]
    rcases hCG with hCG|hCG <;> rcases hWG with hWG|hWG <;> omega
  refine ⟨⟨B,C,W,hBL,hCL,hWL,by unfold code; omega,hBR,hC9,hW9,hn,
    h.b_pos,h.c_pos,hwp,hw,hBG,hCG,hWG,?_⟩⟩
  intro k
  fin_cases k
  · simpa [← hB.2.1,← hC.2.1,← hW.2.1] using prime_val_support hp hap h.primitive hw
  · simpa [← hB.2.2,← hC.2.2,← hW.2.2] using prime_val_support hq haq h.primitive hw

theorem primitiveCuboid_extract {p q b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h3p : 3 < p) (hpq : p < q)
    (h : PrimitiveCuboid (3*p*q) b c) :
    ∃ w : ℕ, Nonempty (TableInput p q b c w) ∨ Nonempty (TableInput p q c b w) := by
  obtain ⟨w,hw⟩ := h.face_bc
  rw [← pow_two] at hw
  refine ⟨w,?_⟩
  rcases three_dvd_one hw with hb|hc
  · exact Or.inl (inputs_of_three_dvd hp hq h3p hpq h hb hw)
  · exact Or.inr (inputs_of_three_dvd hp hq h3p hpq h.swap hc (by rwa [add_comm]))

def labelAt (n : ℕ) : Label := (n/9,n/3%3,n%3)
theorem labelAt_code {e : Label} (h : legal e) : labelAt (code e) = e := by
  rcases e with ⟨i,j,k⟩
  change i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2 at h
  change ((9*i+3*j+k)/9,(9*i+3*j+k)/3%3,(9*i+3*j+k)%3) = (i,j,k)
  congr 2 <;> omega

theorem code_injective_on_legal {e f : Label} (he : legal e) (hf : legal f)
    (h : code e = code f) : e=f := by
  rw [← labelAt_code he,← labelAt_code hf,h]

theorem code_neq_CW {p q b c w : ℕ} (t : TableInput p q b c w) :
    code t.C ≠ code t.W := fun h => t.neCW (code_injective_on_legal t.hC t.hW h)

theorem gap_real {p q x : ℕ} {e : Label} (h : gap p q x e) :
    (2 : ℝ)*(x:ℝ) = |(divisor p q (comp e):ℝ)-(divisor p q e:ℝ)| := by
  rcases h with h|h
  · have h' : (divisor p q e:ℝ)+2*(x:ℝ)=(divisor p q (comp e):ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith [show (0:ℝ) ≤ (x:ℝ) by positivity])]
    linarith
  · have h' : (divisor p q (comp e):ℝ)+2*(x:ℝ)=(divisor p q e:ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith [show (0:ℝ) ≤ (x:ℝ) by positivity])]
    linarith

end Cuboid3pqExtract


namespace Cuboid3pqFinish
set_option maxHeartbeats 20000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev Label := ℕ × ℕ × ℕ

def gapSq (p q : ℤ) (e : Label) : ℤ :=
  3^(2*e.1)*p^(2*e.2.1)*q^(2*e.2.2) +
  3^(4-2*e.1)*p^(4-2*e.2.1)*q^(4-2*e.2.2) - 18*p^2*q^2

lemma absDvd {r : ℕ} {z : ℤ} : (r : ℤ)^2 ∣ z ↔ r^2 ∣ z.natAbs := by
  rw [← Int.natCast_pow, Int.natCast_dvd]

lemma cancelAbs {r : ℕ} {c z : ℤ} (hc : r.Coprime c.natAbs)
    (h : (r : ℤ)^2 ∣ c*z) : (r : ℤ)^2 ∣ z := by
  rw [absDvd, Int.natAbs_mul] at h
  exact absDvd.mpr ((hc.pow_left 2).dvd_of_dvd_mul_left h)

lemma cancelConst {r c : ℕ} {z : ℤ} (hc : r.Coprime c)
    (h : (r : ℤ)^2 ∣ (c : ℤ)*z) : (r : ℤ)^2 ∣ z :=
  cancelAbs (by simpa using hc) h

lemma cancelPow {r s k : ℕ} {z : ℤ} (hc : r.Coprime s)
    (h : (r : ℤ)^2 ∣ (s : ℤ)^k*z) : (r : ℤ)^2 ∣ z :=
  cancelAbs (by simpa [Int.natAbs_pow] using hc.pow_right k) h

lemma primeCoprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun h =>
      (Nat.dvd_prime hq).mp h |>.elim (fun h1 => by have := hp.two_le; omega)
        (fun h2 => hne h2))

lemma noLeDvd {d z : ℤ} (hz : 0 < z) (h : z < d) (hd : d ∣ z) : False :=
  (not_le_of_gt h) (Int.le_of_dvd hz hd)

lemma noMonomial {r : ℕ} {c : ℤ} (hrp : r.Prime) (hr : 5 ≤ r)
    (hcs : c.natAbs ∈ ([8,10,71,72,80,89,90] : List ℕ))
    (h : (r : ℤ)^2 ∣ c) : False := by
  have hC : 0 < c.natAbs ∧ c.natAbs ≤ 90 := by
    simp at hcs
    omega
  have hm := absDvd.mp h
  have hle := Nat.le_of_dvd hC.1 hm
  have hhi : r ≤ 9 := by
    by_contra! hh
    nlinarith
  have hh : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hh with h5|h6|h7|h8|h9
  · subst r
    simp at hcs
    rcases hcs with e|e|e|e|e|e|e <;> rw [e] at hm <;> norm_num at hm
  · subst r; exact (by decide : ¬ Nat.Prime 6) hrp
  · subst r
    simp at hcs
    rcases hcs with e|e|e|e|e|e|e <;> rw [e] at hm <;> norm_num at hm
  · subst r; exact (by decide : ¬ Nat.Prime 8) hrp
  · subst r; exact (by decide : ¬ Nat.Prime 9) hrp

lemma coprime3 {r : ℕ} (hr : r.Prime) (h3 : 3 < r) : r.Coprime 3 :=
  primeCoprime hr (by decide) (by omega)

lemma twoApart {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hpq : p < q) :
    5 ≤ p ∧ p+2 ≤ q := by
  rcases hp.eq_two_or_odd with h|h <;> rcases hq.eq_two_or_odd with j|j <;> omega

lemma noLinear {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hpq : p < q)
    {c : ℤ} (hc : c = -81 ∨ c = -9 ∨ c = 9 ∨ c = -1)
    (h : (q : ℤ)^2 ∣ (p : ℤ)^2 + c) : False := by
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
  have hstep' : (p:ℤ)+2 ≤ (q:ℤ) := by exact_mod_cast hstep
  have hgap : (p:ℤ)^2 + 24 ≤ (q:ℤ)^2 := by nlinarith
  rcases hc with h81|h9|h9|h1
  · subst c
    by_cases h11 : 11 ≤ p
    · have h11' : (11:ℤ) ≤ (p:ℤ) := by exact_mod_cast h11
      exact noLeDvd (by nlinarith) (by linarith) h
    · rcases hp.eq_two_or_odd with hh|hh
      · omega
      have hpCases : p = 5 ∨ p = 7 ∨ p = 9 := by omega
      rcases hpCases with e|e|e
      · subst p
        have hd : (q:ℤ)^2 ∣ (56:ℤ) := by simpa using Int.dvd_neg.mpr h
        by_cases eq : q = 7
        · subst q
          norm_num at hd
        · have hq8 : (8 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show 8 ≤ q by omega)
          exact noLeDvd (by norm_num) (by nlinarith) hd
      · subst p
        have hd : (q:ℤ)^2 ∣ (32:ℤ) := by simpa using Int.dvd_neg.mpr h
        exact noLeDvd (by norm_num) (by nlinarith) hd
      · subst p
        exact (by decide : ¬ Nat.Prime 9) hp
  · subst c
    exact noLeDvd (by nlinarith) (by linarith) h
  · subst c
    exact noLeDvd (by nlinarith) (by linarith) h
  · subst c
    exact noLeDvd (by nlinarith) (by linarith) h


lemma splitSquare {r : ℕ} (hr : r.Prime) {a b : ℤ}
    (hn : ¬ ((r:ℤ) ∣ b-a)) (h : (r:ℤ)^2 ∣ a*b) :
    (r:ℤ)^2 ∣ a ∨ (r:ℤ)^2 ∣ b := by
  have h' := absDvd.mp h
  rw [Int.natAbs_mul] at h'
  have hd : r ∣ r^2 := ⟨r, by ring⟩
  rcases hr.dvd_mul.mp (hd.trans h') with ha|hb
  · have hco : r.Coprime b.natAbs := hr.coprime_iff_not_dvd.mpr fun hbo =>
      hn (Int.dvd_sub (Int.natCast_dvd.mpr hbo) (Int.natCast_dvd.mpr ha))
    exact Or.inl (absDvd.mpr ((hco.pow_left 2).dvd_of_dvd_mul_right h'))
  · have hco : r.Coprime a.natAbs := hr.coprime_iff_not_dvd.mpr fun hao =>
      hn (Int.dvd_sub (Int.natCast_dvd.mpr hb) (Int.natCast_dvd.mpr hao))
    exact Or.inr (absDvd.mpr ((hco.pow_left 2).dvd_of_dvd_mul_left h'))

lemma noFactored {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hpq : p < q)
    {s t : ℤ} (hst : (s = (p:ℤ)^2 ∧ t = 3) ∨ (s = 3*(p:ℤ) ∧ t = 1))
    (h : (q:ℤ)^2 ∣ (s-t)*(s+t)) : False := by
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
  have hstep' : (p:ℤ)+2 ≤ (q:ℤ) := by exact_mod_cast hstep
  have hgap : (p:ℤ)^2 + 24 ≤ (q:ℤ)^2 := by nlinarith
  have hq7 : (7:ℤ) ≤ (q:ℤ) := by linarith
  rcases hst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hx : ¬ ((q:ℤ) ∣ ((p:ℤ)^2+3)-((p:ℤ)^2-3)) := by
      intro h0
      exact noLeDvd (by norm_num : (0:ℤ)<6) (by linarith) (by convert h0 using 1 <;> ring)
    rcases splitSquare hq hx h with h|h
    · exact noLeDvd (by nlinarith) (by linarith) h
    · exact noLeDvd (by nlinarith) (by linarith) h
  · have hx : ¬ ((q:ℤ) ∣ (3*(p:ℤ)+1)-(3*(p:ℤ)-1)) := by
      intro h0
      exact noLeDvd (by norm_num : (0:ℤ)<2) (by linarith) (by convert h0 using 1 <;> ring)
    rcases splitSquare hq hx h with h|h
    · exact noLeDvd (by linarith) (by nlinarith) h
    · exact noLeDvd (by linarith) (by nlinarith) h

lemma noCoupled {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hpq : p < q)
    (hQ : (q:ℤ)^2 ∣ 9*(p:ℤ)^2+1) (hP : (p:ℤ)^2 ∣ (q:ℤ)^2-1) : False := by
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
  have hstep' : (p:ℤ)+2 ≤ (q:ℤ) := by exact_mod_cast hstep
  have hl := Int.le_of_dvd (by positivity : (0:ℤ)<9*(p:ℤ)^2+1) hQ
  have hqle : (q:ℤ) ≤ 3*(p:ℤ) := by
    by_contra! hn
    have hinc : 3*(p:ℤ)+1 ≤ (q:ℤ) := by omega
    nlinarith
  have hfac : (p:ℤ)^2 ∣ ((q:ℤ)-1)*((q:ℤ)+1) := by convert hP using 1 <;> ring
  have hx : ¬ ((p:ℤ) ∣ ((q:ℤ)+1)-((q:ℤ)-1)) := by
    intro hh
    rw [show ((q:ℤ)+1)-((q:ℤ)-1) = 2 by ring] at hh
    exact noLeDvd (by norm_num : (0:ℤ)<2) (by linarith) hh
  rcases splitSquare hp hx hfac with h|h
  · exact noLeDvd (by linarith) (by nlinarith) h
  · exact noLeDvd (by linarith) (by nlinarith) h

lemma smallPrime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hlt : p < 11) :
    p = 5 ∨ p = 7 := by
  rcases hp.eq_two_or_odd with h|h
  · omega
  have h0 : p = 5 ∨ p = 7 ∨ p = 9 := by omega
  rcases h0 with h5|h7|h9
  · exact Or.inl h5
  · exact Or.inr h7
  · subst p; exact ((by decide : ¬ Nat.Prime 9) hp).elim

lemma noSizeA {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (h : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,1,0) =
      gapSq (p:ℤ) (q:ℤ) (0,2,2)) : False := by
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
  have hstep' : (p:ℤ)+2 ≤ (q:ℤ) := by exact_mod_cast hstep
  set X : ℤ := (p:ℤ)^2
  set Y : ℤ := (q:ℤ)^2
  have hX : 25 ≤ X := by dsimp [X]; nlinarith
  have hY : X < Y := by dsimp [X,Y]; nlinarith
  have hYpos : 0 < Y := by linarith
  have hXnon : 0 ≤ X := by linarith
  have hh : (81*X+9-X^2)*Y^2 -18*X*Y +9*X^2+X-81 = 0 := by
    dsimp [X,Y]
    simp only [gapSq, Prod.fst, Prod.snd] at h
    norm_num at h
    linear_combination h
  have hM := mul_nonneg hXnon (show 0 ≤ Y-X by linarith)
  have hN := mul_nonneg hYpos.le (show 0 ≤ Y-X by linarith)
  by_cases h11 : 11 ≤ p
  · have h11' : (11:ℤ) ≤ (p:ℤ) := by exact_mod_cast h11
    have hX121 : 121 ≤ X := by dsimp [X]; nlinarith
    have hco : 81*X+9-X^2 ≤ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ X-121 by linarith) (show 0 ≤ X-81 by linarith)]
    have hterm := mul_nonpos_of_nonpos_of_nonneg hco (sq_nonneg Y)
    nlinarith [sq_nonneg (X-1)]
  · have hco : 18 ≤ 81*X+9-X^2 := by
      rcases smallPrime hp h3 (by omega) with h5|h7 <;> subst p <;> norm_num [X]
    have hterm := mul_nonneg (show 0 ≤ (81*X+9-X^2)-18 by linarith) (sq_nonneg Y)
    nlinarith [sq_nonneg (X-1)]

lemma noSizeB {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (h : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,2) =
      gapSq (p:ℤ) (q:ℤ) (0,1,0)) : False := by
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
  have hstep' : (p:ℤ)+2 ≤ (q:ℤ) := by exact_mod_cast hstep
  set X : ℤ := (p:ℤ)^2
  set Y : ℤ := (q:ℤ)^2
  have hX : 25 ≤ X := by dsimp [X]; nlinarith
  have hY : X < Y := by dsimp [X,Y]; nlinarith
  have hYpos : 0 < Y := by linarith
  have hXnon : 0 ≤ X := by linarith
  have hh : (X^2-81*X+9)*Y^2 -18*X*Y +9*X^2-X+81 = 0 := by
    dsimp [X,Y]
    simp only [gapSq, Prod.fst, Prod.snd] at h
    norm_num at h
    linear_combination h
  have hM := mul_nonneg hXnon (show 0 ≤ Y-X by linarith)
  have hN := mul_nonneg hYpos.le (show 0 ≤ Y-X by linarith)
  by_cases h11 : 11 ≤ p
  · have h11' : (11:ℤ) ≤ (p:ℤ) := by exact_mod_cast h11
    have hX121 : 121 ≤ X := by dsimp [X]; nlinarith
    have hco : 18 ≤ X^2-81*X+9 := by
      nlinarith [mul_nonneg (show 0 ≤ X-121 by linarith) (show 0 ≤ X-81 by linarith)]
    have hterm := mul_nonneg (show 0 ≤ (X^2-81*X+9)-18 by linarith) (sq_nonneg Y)
    nlinarith [sq_nonneg (X-1)]
  · have hco : X^2-81*X+9 ≤ 0 := by
      rcases smallPrime hp h3 (by omega) with h5|h7 <;> subst p <;> norm_num [X]
    have hterm := mul_nonpos_of_nonpos_of_nonneg hco (sq_nonneg Y)
    nlinarith [sq_nonneg (X-10)]

lemma noSizeC {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (h : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
  have hstep' : (p:ℤ)+2 ≤ (q:ℤ) := by exact_mod_cast hstep
  by_cases h11 : 11 ≤ q
  · have h11' : (11:ℤ) ≤ (q:ℤ) := by exact_mod_cast h11
    set X : ℤ := (p:ℤ)^2
    set Y : ℤ := (q:ℤ)^2
    have hX : 25 ≤ X := by dsimp [X]; nlinarith
    have hY : 121 ≤ Y := by dsimp [Y]; nlinarith
    have hh : ((Y-81)*X^2 -18*X+9*Y-1)*Y +9*X^2+81 = 0 := by
      dsimp [X,Y]
      simp only [gapSq, Prod.fst, Prod.snd] at h
      norm_num at h
      linear_combination h
    have hx : (X-1)^2 ≥ 0 := sq_nonneg _
    have hco : 0 ≤ (Y-81)*X^2-18*X+9*Y-1 := by
      have hm := mul_nonneg (show 0 ≤ Y-82 by linarith) (sq_nonneg X)
      nlinarith [sq_nonneg (X-9)]
    have hm := mul_nonneg hco (show 0 ≤ Y by linarith)
    nlinarith [sq_nonneg X]
  · rcases smallPrime hq (by omega) (by omega) with h5|h7
    · omega
    · have hP5 : p=5 := by omega
      subst p; subst q
      norm_num [gapSq] at h
lemma final_101_002_012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,1) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,1,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ)*(p:ℤ)^2 + (81:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((9:ℤ) + (1:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (9:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (81:ℤ) * ((p:ℤ)^2 + (-1:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (81:ℤ) * ((p:ℤ)^2 + (-1:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-1:ℤ) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 4
    exact cancelConst hco hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_101_002_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,1) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (80:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((9:ℤ) + (-80:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (80 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_101_010_022 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,1) + gapSq (p:ℤ) (q:ℤ) (0,1,0) =
      gapSq (p:ℤ) (q:ℤ) (0,2,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ) + (1:ℤ)*(p:ℤ)^2 := by
    refine ⟨-((9:ℤ) + (-18:ℤ)*(p:ℤ)^2 + (81:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (9:ℤ)*(p:ℤ)^4 + (-1:ℤ)*(p:ℤ)^4*(q:ℤ)^2), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^0 * (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    apply cancelPow (k := 0) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-81:ℤ) := by
    simpa using hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_101_012_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,1) + gapSq (p:ℤ) (q:ℤ) (0,1,2) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (81:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((9:ℤ) + (-81:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (1:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (9:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    convert Int.dvd_neg.mpr hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-81:ℤ) := by
    simpa using hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_101_020_012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,1) + gapSq (p:ℤ) (q:ℤ) (0,2,0) =
      gapSq (p:ℤ) (q:ℤ) (0,1,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ)*(p:ℤ)^2 + (1:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((9:ℤ) + (81:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (9:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-81:ℤ) := by
    simpa using hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_101_022_010 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,1) + gapSq (p:ℤ) (q:ℤ) (0,2,2) =
      gapSq (p:ℤ) (q:ℤ) (0,1,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (81:ℤ) + (-1:ℤ)*(p:ℤ)^2 := by
    refine ⟨-((9:ℤ) + (-18:ℤ)*(p:ℤ)^2 + (-81:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (9:ℤ)*(p:ℤ)^4 + (1:ℤ)*(p:ℤ)^4*(q:ℤ)^2), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^0 * (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    convert Int.dvd_neg.mpr hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (1:ℤ) * ((p:ℤ)^2 + (-81:ℤ)) := by
    apply cancelPow (k := 0) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-81:ℤ) := by
    simpa using hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_102_001_010 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,1) =
      gapSq (p:ℤ) (q:ℤ) (0,1,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-1:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((1:ℤ) + (9:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-81:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (1:ℤ) * (((3*(p:ℤ))-1)*((3*(p:ℤ))+1)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (1:ℤ) * (((3*(p:ℤ))-1)*((3*(p:ℤ))+1)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ ((3*(p:ℤ))-1)*((3*(p:ℤ))+1) := by
    simpa using hdq1
  exact noFactored hp hq h3 hpq (by right; exact ⟨rfl,rfl⟩) hdq2


lemma final_102_001_012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,1) =
      gapSq (p:ℤ) (q:ℤ) (0,1,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((1:ℤ) + (9:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (9:ℤ) * ((p:ℤ)^2 + (-9:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * ((p:ℤ)^2 + (-9:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-9:ℤ) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_102_001_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,1) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (8:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((1:ℤ) + (-72:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (8 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_001_022 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,1) =
      gapSq (p:ℤ) (q:ℤ) (0,2,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ) + (9:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((1:ℤ) + (9:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (81:ℤ)*(p:ℤ)^4 + (-1:ℤ)*(p:ℤ)^4*(q:ℤ)^2), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^0 * (9:ℤ) * ((((p:ℤ)^2)-3)*(((p:ℤ)^2)+3)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * ((((p:ℤ)^2)-3)*(((p:ℤ)^2)+3)) := by
    apply cancelPow (k := 0) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (((p:ℤ)^2)-3)*(((p:ℤ)^2)+3) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  exact noFactored hp hq h3 hpq (by left; exact ⟨rfl,rfl⟩) hdq2


lemma final_102_002_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (90:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-1:ℤ) + (10:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (90 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_002_011 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,1,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (10:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((-100:ℤ)*(q:ℤ)^2 + (90:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (10 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_002_012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,1,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (10:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((-81:ℤ) + (-18:ℤ)*(q:ℤ)^2 + (-1:ℤ)*(q:ℤ)^4 + (90:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (10 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_002_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (-71:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((-18:ℤ)*(q:ℤ)^2 + (89:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (-71 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_002_021 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,2,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (90:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-81:ℤ) + (10:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (90 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_010_022 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,1,0) =
      gapSq (p:ℤ) (q:ℤ) (0,2,2)) : False := by
  exact noSizeA hp hq h3 hpq hgap


lemma final_102_011_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,1,1) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (-72:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((64:ℤ)*(q:ℤ)^2 + (8:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (-72 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_012_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,1,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (81:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-1:ℤ) + (9:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (1:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (-81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (9:ℤ) * ((p:ℤ)^2 + (9:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * ((p:ℤ)^2 + (9:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (9:ℤ) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_102_012_002 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,1,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (8:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((81:ℤ) + (-18:ℤ)*(q:ℤ)^2 + (1:ℤ)*(q:ℤ)^4 + (-72:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (8 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_012_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,1,2) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (-72:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((81:ℤ) + (-18:ℤ)*(q:ℤ)^2 + (1:ℤ)*(q:ℤ)^4 + (8:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (-72 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_020_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,0) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (10:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-1:ℤ) + (90:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (10 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_020_012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,0) =
      gapSq (p:ℤ) (q:ℤ) (0,1,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdp : (p:ℤ)^2 ∣ (90:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((-81:ℤ) + (-18:ℤ)*(q:ℤ)^2 + (-1:ℤ)*(q:ℤ)^4 + (10:ℤ)*(p:ℤ)^2), ?_⟩
    linear_combination hgap
  have hd : (p:ℤ)^2 ∣ (90 : ℤ) := by
    apply cancelPow (k := 4) hc
    convert hdp using 1 <;> ring
  exact noMonomial hp (by omega) (by decide) hd


lemma final_102_020_021 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,0) =
      gapSq (p:ℤ) (q:ℤ) (0,2,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (10:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-81:ℤ) + (90:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (10 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_021_002 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,1) =
      gapSq (p:ℤ) (q:ℤ) (0,0,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-72:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((81:ℤ) + (8:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (1:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (-72 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_021_012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,1) =
      gapSq (p:ℤ) (q:ℤ) (0,1,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((81:ℤ) + (9:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (-1:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (1:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (9:ℤ) * ((p:ℤ)^2 + (-9:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * ((p:ℤ)^2 + (-9:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-9:ℤ) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_102_021_020 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,1) =
      gapSq (p:ℤ) (q:ℤ) (0,2,0)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (8:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((81:ℤ) + (-72:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (1:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hd : (q:ℤ)^2 ∣ (8 : ℤ) := by
    apply cancelPow (k := 4) hc.symm
    convert hdq using 1 <;> ring
  exact noMonomial hq (by omega) (by decide) hd


lemma final_102_022_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  exact noSizeC hp hq h3 hpq hgap


lemma final_102_022_010 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,0,2) + gapSq (p:ℤ) (q:ℤ) (0,2,2) =
      gapSq (p:ℤ) (q:ℤ) (0,1,0)) : False := by
  exact noSizeB hp hq h3 hpq hgap


lemma final_110_001_022 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,1,0) + gapSq (p:ℤ) (q:ℤ) (0,0,1) =
      gapSq (p:ℤ) (q:ℤ) (0,2,2)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (-81:ℤ) + (9:ℤ)*(p:ℤ)^2 := by
    refine ⟨-((1:ℤ) + (-18:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (81:ℤ)*(p:ℤ)^4 + (-1:ℤ)*(p:ℤ)^4*(q:ℤ)^2), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^0 * (9:ℤ) * ((p:ℤ)^2 + (-9:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * ((p:ℤ)^2 + (-9:ℤ)) := by
    apply cancelPow (k := 0) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (-9:ℤ) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_110_002_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,1,0) + gapSq (p:ℤ) (q:ℤ) (0,0,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (9:ℤ)*(p:ℤ)^2 + (81:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-1:ℤ) + (1:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (-81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (9:ℤ) * (9*(p:ℤ)^2+1) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * (9*(p:ℤ)^2+1) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ 9*(p:ℤ)^2+1 := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  have hdp : (p:ℤ)^2 ∣ (-1:ℤ)*(q:ℤ)^2 + (1:ℤ)*(q:ℤ)^4 := by
    refine ⟨-((9:ℤ) + (-18:ℤ)*(q:ℤ)^2 + (9:ℤ)*(q:ℤ)^4 + (81:ℤ)*(p:ℤ)^2 + (-81:ℤ)*(p:ℤ)^2*(q:ℤ)^2), ?_⟩
    linear_combination hgap
  have hdp0 : (p:ℤ)^2 ∣ (q:ℤ)^2 * (1:ℤ) * ((q:ℤ)^2-1) := by
    convert hdp using 1 <;> ring
  have hdp1 : (p:ℤ)^2 ∣ (1:ℤ) * ((q:ℤ)^2-1) := by
    apply cancelPow (k := 2) hc
    convert hdp0 using 1 <;> ring
  have hdp2 : (p:ℤ)^2 ∣ (q:ℤ)^2-1 := by
    simpa using hdp1
  exact noCoupled hp hq h3 hpq hdq2 hdp2


lemma final_110_020_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,1,0) + gapSq (p:ℤ) (q:ℤ) (0,2,0) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (9:ℤ)*(p:ℤ)^2 + (1:ℤ)*(p:ℤ)^4 := by
    refine ⟨-((-1:ℤ) + (81:ℤ)*(q:ℤ)^2 + (-18:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (-81:ℤ)*(p:ℤ)^4), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^2 * (1:ℤ) * ((p:ℤ)^2 + (9:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (1:ℤ) * ((p:ℤ)^2 + (9:ℤ)) := by
    apply cancelPow (k := 2) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (9:ℤ) := by
    simpa using hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


lemma final_110_022_001 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q)
    (hgap : gapSq (p:ℤ) (q:ℤ) (1,1,0) + gapSq (p:ℤ) (q:ℤ) (0,2,2) =
      gapSq (p:ℤ) (q:ℤ) (0,0,1)) : False := by
  have hc := primeCoprime hp hq (by omega)
  have ⟨hp5,hstep⟩ := twoApart hp hq h3 hpq
  norm_num [gapSq] at hgap
  have hdq : (q:ℤ)^2 ∣ (81:ℤ) + (9:ℤ)*(p:ℤ)^2 := by
    refine ⟨-((-1:ℤ) + (-18:ℤ)*(p:ℤ)^2 + (9:ℤ)*(p:ℤ)^2*(q:ℤ)^2 + (-81:ℤ)*(p:ℤ)^4 + (1:ℤ)*(p:ℤ)^4*(q:ℤ)^2), ?_⟩
    linear_combination hgap
  have hdq0 : (q:ℤ)^2 ∣ (p:ℤ)^0 * (9:ℤ) * ((p:ℤ)^2 + (9:ℤ)) := by
    convert hdq using 1 <;> ring
  have hdq1 : (q:ℤ)^2 ∣ (9:ℤ) * ((p:ℤ)^2 + (9:ℤ)) := by
    apply cancelPow (k := 0) hc.symm
    convert hdq0 using 1 <;> ring
  have hdq2 : (q:ℤ)^2 ∣ (p:ℤ)^2 + (9:ℤ) := by
    have hco := (coprime3 hq (by omega : 3 < q)).pow_right 2
    exact cancelConst hco hdq1
  exact noLinear hp hq h3 hpq (by decide) hdq2


def survivors : List (Label × Label × Label) :=
  [((1,0,1),(0,0,2),(0,1,2)),
   ((1,0,1),(0,0,2),(0,2,0)),
   ((1,0,1),(0,1,0),(0,2,2)),
   ((1,0,1),(0,1,2),(0,2,0)),
   ((1,0,1),(0,2,0),(0,1,2)),
   ((1,0,1),(0,2,2),(0,1,0)),
   ((1,0,2),(0,0,1),(0,1,0)),
   ((1,0,2),(0,0,1),(0,1,2)),
   ((1,0,2),(0,0,1),(0,2,0)),
   ((1,0,2),(0,0,1),(0,2,2)),
   ((1,0,2),(0,0,2),(0,0,1)),
   ((1,0,2),(0,0,2),(0,1,1)),
   ((1,0,2),(0,0,2),(0,1,2)),
   ((1,0,2),(0,0,2),(0,2,0)),
   ((1,0,2),(0,0,2),(0,2,1)),
   ((1,0,2),(0,1,0),(0,2,2)),
   ((1,0,2),(0,1,1),(0,2,0)),
   ((1,0,2),(0,1,2),(0,0,1)),
   ((1,0,2),(0,1,2),(0,0,2)),
   ((1,0,2),(0,1,2),(0,2,0)),
   ((1,0,2),(0,2,0),(0,0,1)),
   ((1,0,2),(0,2,0),(0,1,2)),
   ((1,0,2),(0,2,0),(0,2,1)),
   ((1,0,2),(0,2,1),(0,0,2)),
   ((1,0,2),(0,2,1),(0,1,2)),
   ((1,0,2),(0,2,1),(0,2,0)),
   ((1,0,2),(0,2,2),(0,0,1)),
   ((1,0,2),(0,2,2),(0,1,0)),
   ((1,1,0),(0,0,1),(0,2,2)),
   ((1,1,0),(0,0,2),(0,0,1)),
   ((1,1,0),(0,2,0),(0,0,1)),
   ((1,1,0),(0,2,2),(0,0,1))]

theorem finish32 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < p) (hpq : p < q) {b c w : Label}
    (hcases : (b,c,w) ∈ survivors)
    (hgap : gapSq (p:ℤ) (q:ℤ) b + gapSq (p:ℤ) (q:ℤ) c = gapSq (p:ℤ) (q:ℤ) w) :
    False := by
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hcases
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h
    exact final_101_002_012 hp hq h3 hpq hgap
  · cases h
    exact final_101_002_020 hp hq h3 hpq hgap
  · cases h
    exact final_101_010_022 hp hq h3 hpq hgap
  · cases h
    exact final_101_012_020 hp hq h3 hpq hgap
  · cases h
    exact final_101_020_012 hp hq h3 hpq hgap
  · cases h
    exact final_101_022_010 hp hq h3 hpq hgap
  · cases h
    exact final_102_001_010 hp hq h3 hpq hgap
  · cases h
    exact final_102_001_012 hp hq h3 hpq hgap
  · cases h
    exact final_102_001_020 hp hq h3 hpq hgap
  · cases h
    exact final_102_001_022 hp hq h3 hpq hgap
  · cases h
    exact final_102_002_001 hp hq h3 hpq hgap
  · cases h
    exact final_102_002_011 hp hq h3 hpq hgap
  · cases h
    exact final_102_002_012 hp hq h3 hpq hgap
  · cases h
    exact final_102_002_020 hp hq h3 hpq hgap
  · cases h
    exact final_102_002_021 hp hq h3 hpq hgap
  · cases h
    exact final_102_010_022 hp hq h3 hpq hgap
  · cases h
    exact final_102_011_020 hp hq h3 hpq hgap
  · cases h
    exact final_102_012_001 hp hq h3 hpq hgap
  · cases h
    exact final_102_012_002 hp hq h3 hpq hgap
  · cases h
    exact final_102_012_020 hp hq h3 hpq hgap
  · cases h
    exact final_102_020_001 hp hq h3 hpq hgap
  · cases h
    exact final_102_020_012 hp hq h3 hpq hgap
  · cases h
    exact final_102_020_021 hp hq h3 hpq hgap
  · cases h
    exact final_102_021_002 hp hq h3 hpq hgap
  · cases h
    exact final_102_021_012 hp hq h3 hpq hgap
  · cases h
    exact final_102_021_020 hp hq h3 hpq hgap
  · cases h
    exact final_102_022_001 hp hq h3 hpq hgap
  · cases h
    exact final_102_022_010 hp hq h3 hpq hgap
  · cases h
    exact final_110_001_022 hp hq h3 hpq hgap
  · cases h
    exact final_110_002_001 hp hq h3 hpq hgap
  · cases h
    exact final_110_020_001 hp hq h3 hpq hgap
  · cases h
    exact final_110_022_001 hp hq h3 hpq hgap

end Cuboid3pqFinish

namespace Cuboid3pqFinal

open Cuboid3pqExtract

theorem realLabel_of_gap {p q z : ℕ} {e : Label} (he : legal e) (hz : 0<z)
    (hg : gap p q z e) :
    Cuboid3pqTable.RealLabelGap (p:ℝ) (q:ℝ) (z:ℝ) e.1 e.2.1 e.2.2 := by
  refine ⟨he.1,he.2.1,he.2.2,by exact_mod_cast hz,?_⟩
  change divisor p q e + 2*z = divisor p q (comp e) ∨
      divisor p q (comp e) + 2*z = divisor p q e at hg
  rcases hg with h | h
  · have H : (divisor p q e : ℝ) + 2*(z:ℝ) = (divisor p q (comp e) : ℝ) := by exact_mod_cast h
    push_cast [divisor, comp] at H
    rw [show (3:ℝ)^(2-e.1)*(p:ℝ)^(2-e.2.1)*(q:ℝ)^(2-e.2.2) -
        (3:ℝ)^e.1*(p:ℝ)^e.2.1*(q:ℝ)^e.2.2 = 2*(z:ℝ) by linarith]
    rw [abs_of_nonneg (by positivity)]
  · have H : (divisor p q (comp e) : ℝ) + 2*(z:ℝ) = (divisor p q e : ℝ) := by exact_mod_cast h
    push_cast [divisor, comp] at H
    rw [show (3:ℝ)^(2-e.1)*(p:ℝ)^(2-e.2.1)*(q:ℝ)^(2-e.2.2) -
        (3:ℝ)^e.1*(p:ℝ)^e.2.1*(q:ℝ)^e.2.2 = -(2*(z:ℝ)) by linarith]
    rw [abs_neg, abs_of_nonneg (by positivity)]

theorem gapSq_of_gap {p q z : ℕ} {e : Label} (he : legal e) (hg : gap p q z e) :
    Cuboid3pqFinish.gapSq (p:ℤ) (q:ℤ) e = (2*(z:ℤ))^2 := by
  obtain ⟨i,j,k⟩ := e
  obtain ⟨hi,hj,hk⟩ := he
  change i≤2 at hi
  change j≤2 at hj
  change k≤2 at hk
  let D : ℤ := 3^i*(p:ℤ)^j*(q:ℤ)^k
  let E : ℤ := 3^(2-i)*(p:ℤ)^(2-j)*(q:ℤ)^(2-k)
  have hprod : D*E = 9*(p:ℤ)^2*(q:ℤ)^2 := by
    calc
      D*E = (3^i*3^(2-i))*((p:ℤ)^j*(p:ℤ)^(2-j))*((q:ℤ)^k*(q:ℤ)^(2-k)) := by dsimp [D,E]; ring
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add,
          Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,Nat.add_sub_of_le hk]; norm_num
  have hd : D^2 = 3^(2*i)*(p:ℤ)^(2*j)*(q:ℤ)^(2*k) := by
    simp [D, mul_pow, pow_mul, Nat.mul_comm]
  have he' : E^2 = 3^(4-2*i)*(p:ℤ)^(4-2*j)*(q:ℤ)^(4-2*k) := by
    rw [show 4-2*i=(2-i)*2 by omega, show 4-2*j=(2-j)*2 by omega, show 4-2*k=(2-k)*2 by omega]
    simp [E, mul_pow, pow_mul]
  have hgap : D+2*(z:ℤ) = E ∨ E+2*(z:ℤ) = D := by
    rcases hg with h | h
    · left
      dsimp [D,E]; exact_mod_cast h
    · right
      dsimp [D,E]; exact_mod_cast h
  unfold Cuboid3pqFinish.gapSq
  change 3^(2*i)*(p:ℤ)^(2*j)*(q:ℤ)^(2*k) +
    3^(4-2*i)*(p:ℤ)^(4-2*j)*(q:ℤ)^(4-2*k) - 18*(p:ℤ)^2*(q:ℤ)^2 = _
  rw [← hd, ← he']
  rcases hgap with h | h
  · have h1 : E-D=2*(z:ℤ) := by linarith
    calc
      _ = (E-D)^2 := by nlinarith [hprod]
      _ = _ := by rw [h1]
  · have h1 : D-E=2*(z:ℤ) := by linarith
    calc
      _ = (D-E)^2 := by nlinarith [hprod]
      _ = _ := by rw [h1]

end Cuboid3pqFinal

namespace Cuboid3pqFinal
open Cuboid3pqExtract

theorem input_survives {p q b c w : ℕ} (hp : p.Prime) (h3 : 3<p)
    (hpq : p<q) (t : TableInput p q b c w) :
    (t.B,t.C,t.W) ∈ Cuboid3pqTable.survivors := by
  have hp5 : 5 ≤ p := by
    by_contra! h
    have H : p=4 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  have hqR : (p:ℝ)<(q:ℝ) := by exact_mod_cast hpq
  have hpR : (5:ℝ)≤(p:ℝ) := by exact_mod_cast hp5
  have hsR : (b:ℝ)^2+(c:ℝ)^2=(w:ℝ)^2 := by exact_mod_cast t.hbc
  have hsz := Cuboid3pqTable.size_table_of_real_gaps hpR hqR
      (realLabel_of_gap t.hB t.bPos t.gapB) (realLabel_of_gap t.hC t.cPos t.gapC)
      (realLabel_of_gap t.hW t.wPos t.gapW) hsR
  have hB : Cuboid3pqTable.natAt (code t.B) = t.B := labelAt_code t.hB
  have hC : Cuboid3pqTable.natAt (code t.C) = t.C := labelAt_code t.hC
  have hW : Cuboid3pqTable.natAt (code t.W) = t.W := labelAt_code t.hW
  have s0 := t.support (0 : Fin 2)
  have s1 := t.support (1 : Fin 2)
  norm_num at s0 s1
  have adm : Cuboid3pqTable.AdmissibleCodes (code t.B) (code t.C) (code t.W) := by
    change code t.C ≠ code t.W ∧
      (¬ ((Cuboid3pqTable.natAt (code t.B)).2.1 = 1 ∧ (Cuboid3pqTable.natAt (code t.C)).2.1 = 1)) ∧
      (¬ ((Cuboid3pqTable.natAt (code t.B)).2.1 = 1 ∧ (Cuboid3pqTable.natAt (code t.W)).2.1 = 1)) ∧
      (¬ ((Cuboid3pqTable.natAt (code t.C)).2.1 = 1 ∧ (Cuboid3pqTable.natAt (code t.W)).2.1 = 1)) ∧
      (¬ ((Cuboid3pqTable.natAt (code t.B)).2.2 = 1 ∧ (Cuboid3pqTable.natAt (code t.C)).2.2 = 1)) ∧
      (¬ ((Cuboid3pqTable.natAt (code t.B)).2.2 = 1 ∧ (Cuboid3pqTable.natAt (code t.W)).2.2 = 1)) ∧
      (¬ ((Cuboid3pqTable.natAt (code t.C)).2.2 = 1 ∧ (Cuboid3pqTable.natAt (code t.W)).2.2 = 1))
    rw [hB,hC,hW]
    exact ⟨code_neq_CW t,fun h => s0.1 h.1 h.2,fun h => s0.2.1 h.1 h.2,
      fun h => s0.2.2 h.1 h.2,fun h => s1.1 h.1 h.2,fun h => s1.2.1 h.1 h.2,fun h => s1.2.2 h.1 h.2⟩
  have hsz' : Cuboid3pqTable.sizePossible (Cuboid3pqTable.rowAt (code t.B))
      (Cuboid3pqTable.rowAt (code t.C)) (Cuboid3pqTable.rowAt (code t.W)) = true := by
    change Cuboid3pqTable.sizePossible
      (Cuboid3pqTable.rowOf (Cuboid3pqTable.natAt (code t.B)).1 (Cuboid3pqTable.natAt (code t.B)).2.1 (Cuboid3pqTable.natAt (code t.B)).2.2)
      (Cuboid3pqTable.rowOf (Cuboid3pqTable.natAt (code t.C)).1 (Cuboid3pqTable.natAt (code t.C)).2.1 (Cuboid3pqTable.natAt (code t.C)).2.2)
      (Cuboid3pqTable.rowOf (Cuboid3pqTable.natAt (code t.W)).1 (Cuboid3pqTable.natAt (code t.W)).2.1 (Cuboid3pqTable.natAt (code t.W)).2.2) = true
    rw [hB,hC,hW]
    exact hsz
  simpa only [hB,hC,hW] using
    (Cuboid3pqTable.tableCoverage _ _ _ t.codeBLo t.codeBHi t.codeCHi t.codeWHi adm hsz')

theorem input_gapSq {p q b c w : ℕ} (t : TableInput p q b c w) :
    Cuboid3pqFinish.gapSq (p:ℤ) (q:ℤ) t.B + Cuboid3pqFinish.gapSq (p:ℤ) (q:ℤ) t.C =
      Cuboid3pqFinish.gapSq (p:ℤ) (q:ℤ) t.W := by
  rw [gapSq_of_gap t.hB t.gapB, gapSq_of_gap t.hC t.gapC, gapSq_of_gap t.hW t.gapW]
  have H : (b:ℤ)^2 + (c:ℤ)^2 = (w:ℤ)^2 := by exact_mod_cast t.hbc
  linarith

end Cuboid3pqFinal

namespace Cuboid3pqFinal
open Cuboid3pqExtract

theorem input_impossible {p q b c w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3<p) (hpq : p<q) (t : TableInput p q b c w) : False := by
  have hM := input_survives hp h3 hpq t
  have lists : Cuboid3pqTable.survivors = Cuboid3pqFinish.survivors := by decide
  rw [lists] at hM
  exact Cuboid3pqFinish.finish32 hp hq h3 hpq hM (input_gapSq t)

/-- A primitive perfect cuboid cannot have odd edge `3*p*q`, with `3 < p < q`
distinct primes. This is an exclusion of one infinite family, not of all cuboids. -/
theorem no_primitive_cuboid_edge_3pq {p q b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h3 : 3<p) (hpq : p<q)
    (h : PrimitiveCuboid (3*p*q) b c) : False := by
  obtain ⟨w, hb | hc⟩ := primitiveCuboid_extract hp hq h3 hpq h
  · obtain ⟨t⟩ := hb
    exact input_impossible hp hq h3 hpq t
  · obtain ⟨t⟩ := hc
    exact input_impossible hp hq h3 hpq t

end Cuboid3pqFinal

#print axioms Cuboid3pqTable.tableCoverage
#print axioms Cuboid3pqTable.size_table_of_real_gaps
#print axioms Cuboid3pqExtract.primitiveCuboid_extract
#print axioms Cuboid3pqFinish.finish32
#print axioms Cuboid3pqFinal.no_primitive_cuboid_edge_3pq
