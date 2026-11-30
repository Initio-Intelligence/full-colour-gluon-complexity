import GluonHardness.ColorCertificate

namespace Color

/- Qj = 120 Pj, with order (1,20,27,8s,8a). -/
def Q0 : Tensor4 := fun a b c d =>
  match a.val with
  | 0 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 1 => match b.val with
    | 1 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 2 => match b.val with
    | 2 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 3 => match b.val with
    | 3 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 4 => match b.val with
    | 4 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 5 => match b.val with
    | 5 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 6 => match b.val with
    | 6 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 7 => match b.val with
    | 7 => match c.val with
      | 0 => match d.val with
        | 0 => (15, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (15, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (15, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (15, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (15, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (15, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (15, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (15, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | _ => (0, 0)

def Q1 : Tensor4 := fun a b c d =>
  match a.val with
  | 0 => match b.val with
    | 1 => match c.val with
      | 0 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 3 => (50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 4 => (50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 5 => (50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 6 => (50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-50, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 7 => (60, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (-60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 1 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 1 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-50, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-50, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 1 => match d.val with
        | 7 => (60, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (-60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 2 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 1 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (50, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-50, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-50, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (50, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-50, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (50, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-50, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 2 => match d.val with
        | 7 => (60, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (-60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 3 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 3 => (-50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-50, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (50, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 1 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-50, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, -10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 4 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 4 => (-50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (50, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (50, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 1 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (50, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (50, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-50, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, -10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 5 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 5 => (-50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-50, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (50, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 1 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-50, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (50, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, 10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 6 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 6 => (-50, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (50, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-50, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (50, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-50, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (50, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 1 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-50, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (50, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-50, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (50, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, 10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 7 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 7 => (-60, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 1 => match d.val with
        | 7 => (-60, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 2 => match d.val with
        | 7 => (-60, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, 10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, 10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, -10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, -10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | _ => (0, 0)

def Q2 : Tensor4 := fun a b c d =>
  match a.val with
  | 0 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 0 => (81, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-39, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-39, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-3, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-3, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-3, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-3, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (9, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 1 => (60, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 2 => (60, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 7 => (36, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (0, -12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (0, -12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (0, -12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (0, -12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (36, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 1 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 1 => (60, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 0 => (-39, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (81, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-39, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-3, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-3, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-3, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-3, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (9, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 1 => match d.val with
        | 2 => (60, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 1 => match d.val with
        | 7 => (36, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (0, 12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (0, -12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (0, -12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (0, 12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (36, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 2 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 2 => (60, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 1 => match d.val with
        | 2 => (60, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 0 => (-39, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-39, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (81, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-3, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-3, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-3, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-3, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (9, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 2 => match d.val with
        | 7 => (36, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (0, -12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (0, -12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (0, 12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (0, 12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (36, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 3 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 0 => (-3, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-3, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-3, 0)
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (81, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-39, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-3, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-3, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, -12)
        | 7 => (-27, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 3 => match d.val with
        | 4 => (60, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 1 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, 6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 4 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 3 => match d.val with
        | 4 => (60, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 0 => (-3, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-3, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-3, 0)
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-39, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (81, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-3, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-3, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, -12)
        | 7 => (-27, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 1 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, 6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 5 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 1 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (42, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 0 => (-3, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-3, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-3, 0)
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-3, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-3, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (81, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-39, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, 12)
        | 7 => (-27, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 5 => match d.val with
        | 6 => (60, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, -6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 6 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (42, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 1 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (42, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (42, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 5 => match d.val with
        | 6 => (60, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (60, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 0 => (-3, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-3, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-3, 0)
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-3, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-3, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-39, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (81, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, 12)
        | 7 => (-27, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, -6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 7 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 7 => (36, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (0, -12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (0, -12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (0, -12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (0, -12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (36, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 1 => match d.val with
        | 7 => (36, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (0, 12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (0, -12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (0, -12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (0, 12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (36, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 2 => match d.val with
        | 7 => (36, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (0, -12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (0, -12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (0, 12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (0, 12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (36, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, 6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, 6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, -6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (0, 6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, 6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, -6)
        | 7 => (54, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (54, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 0 => (9, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (9, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (9, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-27, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-27, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-27, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-27, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (81, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | _ => (0, 0)

def Q3 : Tensor4 := fun a b c d =>
  match a.val with
  | 0 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 0 => (24, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (24, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-12, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-12, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-12, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-12, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (-24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (0, 12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (0, 12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (0, 12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (0, 12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 1 => match b.val with
    | 1 => match c.val with
      | 0 => match d.val with
        | 0 => (24, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (24, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-12, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-12, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-12, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-12, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (-24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 1 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (0, -12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (0, 12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (0, 12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (0, -12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 2 => match b.val with
    | 2 => match c.val with
      | 0 => match d.val with
        | 0 => (24, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (24, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-12, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-12, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-12, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-12, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (-24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 2 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (0, 12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (0, 12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (0, -12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (0, -12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 3 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 0 => (-12, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-12, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-12, 0)
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (24, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (24, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-12, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-12, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, 12)
        | 7 => (12, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 1 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, -6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 4 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 0 => (-12, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-12, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-12, 0)
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (24, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (24, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (-12, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (-12, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, 12)
        | 7 => (12, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 1 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, -6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 5 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 1 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 0 => (-12, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-12, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-12, 0)
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-12, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-12, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (24, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (24, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, -12)
        | 7 => (12, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, 6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 6 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (18, 0)
        | 7 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 1 => match d.val with
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (0, -12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 7 => (0, 12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (18, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (18, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (18, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (18, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (0, 12)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 0 => (-12, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-12, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-12, 0)
        | 7 => (0, -12)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (-12, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (-12, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (24, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (24, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (0, -12)
        | 7 => (12, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, 6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 7 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (0, 12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (0, 12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (0, 12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (0, 12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 0 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 1 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (0, -12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (0, 12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (0, 12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (0, -12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 1 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 2 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (0, 12)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (0, 12)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (0, -12)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (0, -12)
        | _ => (0, 0)
      | 7 => match d.val with
        | 2 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, -6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, -6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, 6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, -6)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, 6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (0, -6)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, 6)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, 6)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, 6)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, -6)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, 6)
        | 7 => (6, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (6, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 0 => (-24, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 1 => (-24, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 2 => (-24, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 3 => (12, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 4 => (12, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 5 => (12, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 6 => (12, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 7 => (24, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | _ => (0, 0)

def Q4 : Tensor4 := fun a b c d =>
  match a.val with
  | 0 => match b.val with
    | 1 => match c.val with
      | 0 => match d.val with
        | 1 => (40, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (-40, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 2 => (40, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (-40, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 1 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 1 => (-40, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (40, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 1 => match d.val with
        | 2 => (40, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (-40, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 2 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 2 => (-40, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (40, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 1 => match d.val with
        | 2 => (-40, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (40, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 3 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (40, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (-40, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (-20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 1 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, 10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 4 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (-40, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (40, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (-20, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (20, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 1 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, 10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 5 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 0 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 1 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 1 => (-20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (-20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (40, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (-40, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, -10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 6 => match b.val with
    | 0 => match c.val with
      | 0 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, 10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 1 => match c.val with
      | 0 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (-10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 2 => match c.val with
      | 0 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (-10, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (10, 0)
        | 7 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | _ => (0, 0)
    | 3 => match c.val with
      | 1 => match d.val with
        | 2 => (-20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 5 => (10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 4 => (-10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 2 => (20, 0)
        | _ => (0, 0)
      | 2 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 5 => (-10, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 6 => (-10, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 3 => (10, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 4 => (10, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 1 => (20, 0)
        | _ => (0, 0)
      | 1 => match d.val with
        | 0 => (-20, 0)
        | _ => (0, 0)
      | 3 => match d.val with
        | 4 => (-20, 0)
        | _ => (0, 0)
      | 4 => match d.val with
        | 3 => (20, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 6 => (-40, 0)
        | _ => (0, 0)
      | 6 => match d.val with
        | 5 => (40, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 7 => match c.val with
      | 0 => match d.val with
        | 4 => (0, -10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, 10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, -10)
        | 7 => (30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (-30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | 7 => match b.val with
    | 3 => match c.val with
      | 0 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 2 => (0, -10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 3 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 4 => match c.val with
      | 0 => match d.val with
        | 6 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 5 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 2 => (0, -10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 5 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 7 => match d.val with
        | 4 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 5 => match c.val with
      | 0 => match d.val with
        | 3 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 5 => (0, -10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 1 => (0, -10)
        | _ => (0, 0)
      | 5 => match d.val with
        | 2 => (0, 10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 5 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | 6 => match c.val with
      | 0 => match d.val with
        | 4 => (0, 10)
        | _ => (0, 0)
      | 1 => match d.val with
        | 3 => (0, -10)
        | _ => (0, 0)
      | 2 => match d.val with
        | 6 => (0, -10)
        | _ => (0, 0)
      | 3 => match d.val with
        | 1 => (0, 10)
        | _ => (0, 0)
      | 4 => match d.val with
        | 0 => (0, -10)
        | _ => (0, 0)
      | 6 => match d.val with
        | 2 => (0, 10)
        | 7 => (-30, 0)
        | _ => (0, 0)
      | 7 => match d.val with
        | 6 => (30, 0)
        | _ => (0, 0)
      | _ => (0, 0)
    | _ => (0, 0)
  | _ => (0, 0)

def scaledProjector (i : Fin 5) : Tensor4 :=
  match i.val with
  | 0 => Q0
  | 1 => Q1
  | 2 => Q2
  | 3 => Q3
  | _ => Q4

def eigenvalue (i : Fin 5) : Int :=
  match i.val with
  | 0 => 432
  | 1 => 144
  | 2 => 176
  | 3 => 216
  | _ => 504

def projectorRank (i : Fin 5) : Int :=
  match i.val with
  | 0 => 1
  | 1 => 20
  | 2 => 27
  | _ => 8

def zeroTensor : Tensor4 := fun _ _ _ _ => (0,0)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Q0_formula_row0 : ∀ b c d : ColorIndex,
    (Q0) 0 b c d = (tensorScale 15 cupCap) 0 b c d := by decide +kernel

theorem Q0_formula_row1 : ∀ b c d : ColorIndex,
    (Q0) 1 b c d = (tensorScale 15 cupCap) 1 b c d := by decide +kernel

theorem Q0_formula_row2 : ∀ b c d : ColorIndex,
    (Q0) 2 b c d = (tensorScale 15 cupCap) 2 b c d := by decide +kernel

theorem Q0_formula_row3 : ∀ b c d : ColorIndex,
    (Q0) 3 b c d = (tensorScale 15 cupCap) 3 b c d := by decide +kernel

theorem Q0_formula_row4 : ∀ b c d : ColorIndex,
    (Q0) 4 b c d = (tensorScale 15 cupCap) 4 b c d := by decide +kernel

theorem Q0_formula_row5 : ∀ b c d : ColorIndex,
    (Q0) 5 b c d = (tensorScale 15 cupCap) 5 b c d := by decide +kernel

theorem Q0_formula_row6 : ∀ b c d : ColorIndex,
    (Q0) 6 b c d = (tensorScale 15 cupCap) 6 b c d := by decide +kernel

theorem Q0_formula_row7 : ∀ b c d : ColorIndex,
    (Q0) 7 b c d = (tensorScale 15 cupCap) 7 b c d := by decide +kernel

theorem Q0_formula : (Q0) = (tensorScale 15 cupCap) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact Q0_formula_row0 b c d
  · subst a
    exact Q0_formula_row1 b c d
  · subst a
    exact Q0_formula_row2 b c d
  · subst a
    exact Q0_formula_row3 b c d
  · subst a
    exact Q0_formula_row4 b c d
  · subst a
    exact Q0_formula_row5 b c d
  · subst a
    exact Q0_formula_row6 b c d
  · subst a
    exact Q0_formula_row7 b c d

theorem Q1_formula_row0 : ∀ b c d : ColorIndex,
    (Q1) 0 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 0 b c d := by decide +kernel

theorem Q1_formula_row1 : ∀ b c d : ColorIndex,
    (Q1) 1 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 1 b c d := by decide +kernel

theorem Q1_formula_row2 : ∀ b c d : ColorIndex,
    (Q1) 2 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 2 b c d := by decide +kernel

theorem Q1_formula_row3 : ∀ b c d : ColorIndex,
    (Q1) 3 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 3 b c d := by decide +kernel

theorem Q1_formula_row4 : ∀ b c d : ColorIndex,
    (Q1) 4 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 4 b c d := by decide +kernel

theorem Q1_formula_row5 : ∀ b c d : ColorIndex,
    (Q1) 5 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 5 b c d := by decide +kernel

theorem Q1_formula_row6 : ∀ b c d : ColorIndex,
    (Q1) 6 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 6 b c d := by decide +kernel

theorem Q1_formula_row7 : ∀ b c d : ColorIndex,
    (Q1) 7 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) 7 b c d := by decide +kernel

theorem Q1_formula : (Q1) = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale (-60) swap) (tensorScale (-10) FTable))) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact Q1_formula_row0 b c d
  · subst a
    exact Q1_formula_row1 b c d
  · subst a
    exact Q1_formula_row2 b c d
  · subst a
    exact Q1_formula_row3 b c d
  · subst a
    exact Q1_formula_row4 b c d
  · subst a
    exact Q1_formula_row5 b c d
  · subst a
    exact Q1_formula_row6 b c d
  · subst a
    exact Q1_formula_row7 b c d

theorem Q2_formula_row0 : ∀ b c d : ColorIndex,
    (Q2) 0 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 0 b c d := by decide +kernel

theorem Q2_formula_row1 : ∀ b c d : ColorIndex,
    (Q2) 1 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 1 b c d := by decide +kernel

theorem Q2_formula_row2 : ∀ b c d : ColorIndex,
    (Q2) 2 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 2 b c d := by decide +kernel

theorem Q2_formula_row3 : ∀ b c d : ColorIndex,
    (Q2) 3 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 3 b c d := by decide +kernel

theorem Q2_formula_row4 : ∀ b c d : ColorIndex,
    (Q2) 4 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 4 b c d := by decide +kernel

theorem Q2_formula_row5 : ∀ b c d : ColorIndex,
    (Q2) 5 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 5 b c d := by decide +kernel

theorem Q2_formula_row6 : ∀ b c d : ColorIndex,
    (Q2) 6 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 6 b c d := by decide +kernel

theorem Q2_formula_row7 : ∀ b c d : ColorIndex,
    (Q2) 7 b c d = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) 7 b c d := by decide +kernel

theorem Q2_formula : (Q2) = (tensorAdd (tensorScale 60 identity) (tensorAdd (tensorScale 60 swap) (tensorAdd (tensorScale (-15) cupCap) (tensorScale (-6) D2Table)))) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact Q2_formula_row0 b c d
  · subst a
    exact Q2_formula_row1 b c d
  · subst a
    exact Q2_formula_row2 b c d
  · subst a
    exact Q2_formula_row3 b c d
  · subst a
    exact Q2_formula_row4 b c d
  · subst a
    exact Q2_formula_row5 b c d
  · subst a
    exact Q2_formula_row6 b c d
  · subst a
    exact Q2_formula_row7 b c d

theorem Q3_formula_row0 : ∀ b c d : ColorIndex,
    (Q3) 0 b c d = (tensorScale 6 D2Table) 0 b c d := by decide +kernel

theorem Q3_formula_row1 : ∀ b c d : ColorIndex,
    (Q3) 1 b c d = (tensorScale 6 D2Table) 1 b c d := by decide +kernel

theorem Q3_formula_row2 : ∀ b c d : ColorIndex,
    (Q3) 2 b c d = (tensorScale 6 D2Table) 2 b c d := by decide +kernel

theorem Q3_formula_row3 : ∀ b c d : ColorIndex,
    (Q3) 3 b c d = (tensorScale 6 D2Table) 3 b c d := by decide +kernel

theorem Q3_formula_row4 : ∀ b c d : ColorIndex,
    (Q3) 4 b c d = (tensorScale 6 D2Table) 4 b c d := by decide +kernel

theorem Q3_formula_row5 : ∀ b c d : ColorIndex,
    (Q3) 5 b c d = (tensorScale 6 D2Table) 5 b c d := by decide +kernel

theorem Q3_formula_row6 : ∀ b c d : ColorIndex,
    (Q3) 6 b c d = (tensorScale 6 D2Table) 6 b c d := by decide +kernel

theorem Q3_formula_row7 : ∀ b c d : ColorIndex,
    (Q3) 7 b c d = (tensorScale 6 D2Table) 7 b c d := by decide +kernel

theorem Q3_formula : (Q3) = (tensorScale 6 D2Table) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact Q3_formula_row0 b c d
  · subst a
    exact Q3_formula_row1 b c d
  · subst a
    exact Q3_formula_row2 b c d
  · subst a
    exact Q3_formula_row3 b c d
  · subst a
    exact Q3_formula_row4 b c d
  · subst a
    exact Q3_formula_row5 b c d
  · subst a
    exact Q3_formula_row6 b c d
  · subst a
    exact Q3_formula_row7 b c d

theorem Q4_formula_row0 : ∀ b c d : ColorIndex,
    (Q4) 0 b c d = (tensorScale 10 FTable) 0 b c d := by decide +kernel

theorem Q4_formula_row1 : ∀ b c d : ColorIndex,
    (Q4) 1 b c d = (tensorScale 10 FTable) 1 b c d := by decide +kernel

theorem Q4_formula_row2 : ∀ b c d : ColorIndex,
    (Q4) 2 b c d = (tensorScale 10 FTable) 2 b c d := by decide +kernel

theorem Q4_formula_row3 : ∀ b c d : ColorIndex,
    (Q4) 3 b c d = (tensorScale 10 FTable) 3 b c d := by decide +kernel

theorem Q4_formula_row4 : ∀ b c d : ColorIndex,
    (Q4) 4 b c d = (tensorScale 10 FTable) 4 b c d := by decide +kernel

theorem Q4_formula_row5 : ∀ b c d : ColorIndex,
    (Q4) 5 b c d = (tensorScale 10 FTable) 5 b c d := by decide +kernel

theorem Q4_formula_row6 : ∀ b c d : ColorIndex,
    (Q4) 6 b c d = (tensorScale 10 FTable) 6 b c d := by decide +kernel

theorem Q4_formula_row7 : ∀ b c d : ColorIndex,
    (Q4) 7 b c d = (tensorScale 10 FTable) 7 b c d := by decide +kernel

theorem Q4_formula : (Q4) = (tensorScale 10 FTable) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact Q4_formula_row0 b c d
  · subst a
    exact Q4_formula_row1 b c d
  · subst a
    exact Q4_formula_row2 b c d
  · subst a
    exact Q4_formula_row3 b c d
  · subst a
    exact Q4_formula_row4 b c d
  · subst a
    exact Q4_formula_row5 b c d
  · subst a
    exact Q4_formula_row6 b c d
  · subst a
    exact Q4_formula_row7 b c d

theorem orthogonal_0_0_row0 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 0 b c d = (tensorScale 120 Q0) 0 b c d := by decide +kernel

theorem orthogonal_0_0_row1 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 1 b c d = (tensorScale 120 Q0) 1 b c d := by decide +kernel

theorem orthogonal_0_0_row2 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 2 b c d = (tensorScale 120 Q0) 2 b c d := by decide +kernel

theorem orthogonal_0_0_row3 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 3 b c d = (tensorScale 120 Q0) 3 b c d := by decide +kernel

theorem orthogonal_0_0_row4 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 4 b c d = (tensorScale 120 Q0) 4 b c d := by decide +kernel

theorem orthogonal_0_0_row5 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 5 b c d = (tensorScale 120 Q0) 5 b c d := by decide +kernel

theorem orthogonal_0_0_row6 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 6 b c d = (tensorScale 120 Q0) 6 b c d := by decide +kernel

theorem orthogonal_0_0_row7 : ∀ b c d : ColorIndex,
    (compose Q0 Q0) 7 b c d = (tensorScale 120 Q0) 7 b c d := by decide +kernel

theorem orthogonal_0_0 : (compose Q0 Q0) = (tensorScale 120 Q0) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_0_0_row0 b c d
  · subst a
    exact orthogonal_0_0_row1 b c d
  · subst a
    exact orthogonal_0_0_row2 b c d
  · subst a
    exact orthogonal_0_0_row3 b c d
  · subst a
    exact orthogonal_0_0_row4 b c d
  · subst a
    exact orthogonal_0_0_row5 b c d
  · subst a
    exact orthogonal_0_0_row6 b c d
  · subst a
    exact orthogonal_0_0_row7 b c d

theorem orthogonal_0_1_row0 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_0_1_row1 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_0_1_row2 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_0_1_row3 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_0_1_row4 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_0_1_row5 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_0_1_row6 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_0_1_row7 : ∀ b c d : ColorIndex,
    (compose Q0 Q1) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_0_1 : (compose Q0 Q1) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_0_1_row0 b c d
  · subst a
    exact orthogonal_0_1_row1 b c d
  · subst a
    exact orthogonal_0_1_row2 b c d
  · subst a
    exact orthogonal_0_1_row3 b c d
  · subst a
    exact orthogonal_0_1_row4 b c d
  · subst a
    exact orthogonal_0_1_row5 b c d
  · subst a
    exact orthogonal_0_1_row6 b c d
  · subst a
    exact orthogonal_0_1_row7 b c d

theorem orthogonal_0_2_row0 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_0_2_row1 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_0_2_row2 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_0_2_row3 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_0_2_row4 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_0_2_row5 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_0_2_row6 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_0_2_row7 : ∀ b c d : ColorIndex,
    (compose Q0 Q2) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_0_2 : (compose Q0 Q2) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_0_2_row0 b c d
  · subst a
    exact orthogonal_0_2_row1 b c d
  · subst a
    exact orthogonal_0_2_row2 b c d
  · subst a
    exact orthogonal_0_2_row3 b c d
  · subst a
    exact orthogonal_0_2_row4 b c d
  · subst a
    exact orthogonal_0_2_row5 b c d
  · subst a
    exact orthogonal_0_2_row6 b c d
  · subst a
    exact orthogonal_0_2_row7 b c d

theorem orthogonal_0_3_row0 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_0_3_row1 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_0_3_row2 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_0_3_row3 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_0_3_row4 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_0_3_row5 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_0_3_row6 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_0_3_row7 : ∀ b c d : ColorIndex,
    (compose Q0 Q3) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_0_3 : (compose Q0 Q3) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_0_3_row0 b c d
  · subst a
    exact orthogonal_0_3_row1 b c d
  · subst a
    exact orthogonal_0_3_row2 b c d
  · subst a
    exact orthogonal_0_3_row3 b c d
  · subst a
    exact orthogonal_0_3_row4 b c d
  · subst a
    exact orthogonal_0_3_row5 b c d
  · subst a
    exact orthogonal_0_3_row6 b c d
  · subst a
    exact orthogonal_0_3_row7 b c d

theorem orthogonal_0_4_row0 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_0_4_row1 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_0_4_row2 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_0_4_row3 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_0_4_row4 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_0_4_row5 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_0_4_row6 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_0_4_row7 : ∀ b c d : ColorIndex,
    (compose Q0 Q4) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_0_4 : (compose Q0 Q4) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_0_4_row0 b c d
  · subst a
    exact orthogonal_0_4_row1 b c d
  · subst a
    exact orthogonal_0_4_row2 b c d
  · subst a
    exact orthogonal_0_4_row3 b c d
  · subst a
    exact orthogonal_0_4_row4 b c d
  · subst a
    exact orthogonal_0_4_row5 b c d
  · subst a
    exact orthogonal_0_4_row6 b c d
  · subst a
    exact orthogonal_0_4_row7 b c d

theorem orthogonal_1_0_row0 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_1_0_row1 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_1_0_row2 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_1_0_row3 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_1_0_row4 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_1_0_row5 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_1_0_row6 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_1_0_row7 : ∀ b c d : ColorIndex,
    (compose Q1 Q0) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_1_0 : (compose Q1 Q0) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_1_0_row0 b c d
  · subst a
    exact orthogonal_1_0_row1 b c d
  · subst a
    exact orthogonal_1_0_row2 b c d
  · subst a
    exact orthogonal_1_0_row3 b c d
  · subst a
    exact orthogonal_1_0_row4 b c d
  · subst a
    exact orthogonal_1_0_row5 b c d
  · subst a
    exact orthogonal_1_0_row6 b c d
  · subst a
    exact orthogonal_1_0_row7 b c d

theorem orthogonal_1_1_row0 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 0 b c d = (tensorScale 120 Q1) 0 b c d := by decide +kernel

theorem orthogonal_1_1_row1 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 1 b c d = (tensorScale 120 Q1) 1 b c d := by decide +kernel

theorem orthogonal_1_1_row2 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 2 b c d = (tensorScale 120 Q1) 2 b c d := by decide +kernel

theorem orthogonal_1_1_row3 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 3 b c d = (tensorScale 120 Q1) 3 b c d := by decide +kernel

theorem orthogonal_1_1_row4 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 4 b c d = (tensorScale 120 Q1) 4 b c d := by decide +kernel

theorem orthogonal_1_1_row5 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 5 b c d = (tensorScale 120 Q1) 5 b c d := by decide +kernel

theorem orthogonal_1_1_row6 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 6 b c d = (tensorScale 120 Q1) 6 b c d := by decide +kernel

theorem orthogonal_1_1_row7 : ∀ b c d : ColorIndex,
    (compose Q1 Q1) 7 b c d = (tensorScale 120 Q1) 7 b c d := by decide +kernel

theorem orthogonal_1_1 : (compose Q1 Q1) = (tensorScale 120 Q1) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_1_1_row0 b c d
  · subst a
    exact orthogonal_1_1_row1 b c d
  · subst a
    exact orthogonal_1_1_row2 b c d
  · subst a
    exact orthogonal_1_1_row3 b c d
  · subst a
    exact orthogonal_1_1_row4 b c d
  · subst a
    exact orthogonal_1_1_row5 b c d
  · subst a
    exact orthogonal_1_1_row6 b c d
  · subst a
    exact orthogonal_1_1_row7 b c d

theorem orthogonal_1_2_row0 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_1_2_row1 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_1_2_row2 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_1_2_row3 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_1_2_row4 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_1_2_row5 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_1_2_row6 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_1_2_row7 : ∀ b c d : ColorIndex,
    (compose Q1 Q2) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_1_2 : (compose Q1 Q2) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_1_2_row0 b c d
  · subst a
    exact orthogonal_1_2_row1 b c d
  · subst a
    exact orthogonal_1_2_row2 b c d
  · subst a
    exact orthogonal_1_2_row3 b c d
  · subst a
    exact orthogonal_1_2_row4 b c d
  · subst a
    exact orthogonal_1_2_row5 b c d
  · subst a
    exact orthogonal_1_2_row6 b c d
  · subst a
    exact orthogonal_1_2_row7 b c d

theorem orthogonal_1_3_row0 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_1_3_row1 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_1_3_row2 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_1_3_row3 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_1_3_row4 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_1_3_row5 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_1_3_row6 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_1_3_row7 : ∀ b c d : ColorIndex,
    (compose Q1 Q3) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_1_3 : (compose Q1 Q3) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_1_3_row0 b c d
  · subst a
    exact orthogonal_1_3_row1 b c d
  · subst a
    exact orthogonal_1_3_row2 b c d
  · subst a
    exact orthogonal_1_3_row3 b c d
  · subst a
    exact orthogonal_1_3_row4 b c d
  · subst a
    exact orthogonal_1_3_row5 b c d
  · subst a
    exact orthogonal_1_3_row6 b c d
  · subst a
    exact orthogonal_1_3_row7 b c d

theorem orthogonal_1_4_row0 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_1_4_row1 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_1_4_row2 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_1_4_row3 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_1_4_row4 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_1_4_row5 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_1_4_row6 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_1_4_row7 : ∀ b c d : ColorIndex,
    (compose Q1 Q4) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_1_4 : (compose Q1 Q4) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_1_4_row0 b c d
  · subst a
    exact orthogonal_1_4_row1 b c d
  · subst a
    exact orthogonal_1_4_row2 b c d
  · subst a
    exact orthogonal_1_4_row3 b c d
  · subst a
    exact orthogonal_1_4_row4 b c d
  · subst a
    exact orthogonal_1_4_row5 b c d
  · subst a
    exact orthogonal_1_4_row6 b c d
  · subst a
    exact orthogonal_1_4_row7 b c d

theorem orthogonal_2_0_row0 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_2_0_row1 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_2_0_row2 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_2_0_row3 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_2_0_row4 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_2_0_row5 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_2_0_row6 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_2_0_row7 : ∀ b c d : ColorIndex,
    (compose Q2 Q0) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_2_0 : (compose Q2 Q0) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_2_0_row0 b c d
  · subst a
    exact orthogonal_2_0_row1 b c d
  · subst a
    exact orthogonal_2_0_row2 b c d
  · subst a
    exact orthogonal_2_0_row3 b c d
  · subst a
    exact orthogonal_2_0_row4 b c d
  · subst a
    exact orthogonal_2_0_row5 b c d
  · subst a
    exact orthogonal_2_0_row6 b c d
  · subst a
    exact orthogonal_2_0_row7 b c d

theorem orthogonal_2_1_row0 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_2_1_row1 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_2_1_row2 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_2_1_row3 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_2_1_row4 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_2_1_row5 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_2_1_row6 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_2_1_row7 : ∀ b c d : ColorIndex,
    (compose Q2 Q1) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_2_1 : (compose Q2 Q1) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_2_1_row0 b c d
  · subst a
    exact orthogonal_2_1_row1 b c d
  · subst a
    exact orthogonal_2_1_row2 b c d
  · subst a
    exact orthogonal_2_1_row3 b c d
  · subst a
    exact orthogonal_2_1_row4 b c d
  · subst a
    exact orthogonal_2_1_row5 b c d
  · subst a
    exact orthogonal_2_1_row6 b c d
  · subst a
    exact orthogonal_2_1_row7 b c d

theorem orthogonal_2_2_row0 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 0 b c d = (tensorScale 120 Q2) 0 b c d := by decide +kernel

theorem orthogonal_2_2_row1 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 1 b c d = (tensorScale 120 Q2) 1 b c d := by decide +kernel

theorem orthogonal_2_2_row2 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 2 b c d = (tensorScale 120 Q2) 2 b c d := by decide +kernel

theorem orthogonal_2_2_row3 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 3 b c d = (tensorScale 120 Q2) 3 b c d := by decide +kernel

theorem orthogonal_2_2_row4 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 4 b c d = (tensorScale 120 Q2) 4 b c d := by decide +kernel

theorem orthogonal_2_2_row5 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 5 b c d = (tensorScale 120 Q2) 5 b c d := by decide +kernel

theorem orthogonal_2_2_row6 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 6 b c d = (tensorScale 120 Q2) 6 b c d := by decide +kernel

theorem orthogonal_2_2_row7 : ∀ b c d : ColorIndex,
    (compose Q2 Q2) 7 b c d = (tensorScale 120 Q2) 7 b c d := by decide +kernel

theorem orthogonal_2_2 : (compose Q2 Q2) = (tensorScale 120 Q2) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_2_2_row0 b c d
  · subst a
    exact orthogonal_2_2_row1 b c d
  · subst a
    exact orthogonal_2_2_row2 b c d
  · subst a
    exact orthogonal_2_2_row3 b c d
  · subst a
    exact orthogonal_2_2_row4 b c d
  · subst a
    exact orthogonal_2_2_row5 b c d
  · subst a
    exact orthogonal_2_2_row6 b c d
  · subst a
    exact orthogonal_2_2_row7 b c d

theorem orthogonal_2_3_row0 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_2_3_row1 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_2_3_row2 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_2_3_row3 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_2_3_row4 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_2_3_row5 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_2_3_row6 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_2_3_row7 : ∀ b c d : ColorIndex,
    (compose Q2 Q3) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_2_3 : (compose Q2 Q3) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_2_3_row0 b c d
  · subst a
    exact orthogonal_2_3_row1 b c d
  · subst a
    exact orthogonal_2_3_row2 b c d
  · subst a
    exact orthogonal_2_3_row3 b c d
  · subst a
    exact orthogonal_2_3_row4 b c d
  · subst a
    exact orthogonal_2_3_row5 b c d
  · subst a
    exact orthogonal_2_3_row6 b c d
  · subst a
    exact orthogonal_2_3_row7 b c d

theorem orthogonal_2_4_row0 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_2_4_row1 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_2_4_row2 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_2_4_row3 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_2_4_row4 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_2_4_row5 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_2_4_row6 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_2_4_row7 : ∀ b c d : ColorIndex,
    (compose Q2 Q4) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_2_4 : (compose Q2 Q4) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_2_4_row0 b c d
  · subst a
    exact orthogonal_2_4_row1 b c d
  · subst a
    exact orthogonal_2_4_row2 b c d
  · subst a
    exact orthogonal_2_4_row3 b c d
  · subst a
    exact orthogonal_2_4_row4 b c d
  · subst a
    exact orthogonal_2_4_row5 b c d
  · subst a
    exact orthogonal_2_4_row6 b c d
  · subst a
    exact orthogonal_2_4_row7 b c d

theorem orthogonal_3_0_row0 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_3_0_row1 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_3_0_row2 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_3_0_row3 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_3_0_row4 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_3_0_row5 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_3_0_row6 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_3_0_row7 : ∀ b c d : ColorIndex,
    (compose Q3 Q0) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_3_0 : (compose Q3 Q0) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_3_0_row0 b c d
  · subst a
    exact orthogonal_3_0_row1 b c d
  · subst a
    exact orthogonal_3_0_row2 b c d
  · subst a
    exact orthogonal_3_0_row3 b c d
  · subst a
    exact orthogonal_3_0_row4 b c d
  · subst a
    exact orthogonal_3_0_row5 b c d
  · subst a
    exact orthogonal_3_0_row6 b c d
  · subst a
    exact orthogonal_3_0_row7 b c d

theorem orthogonal_3_1_row0 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_3_1_row1 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_3_1_row2 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_3_1_row3 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_3_1_row4 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_3_1_row5 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_3_1_row6 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_3_1_row7 : ∀ b c d : ColorIndex,
    (compose Q3 Q1) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_3_1 : (compose Q3 Q1) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_3_1_row0 b c d
  · subst a
    exact orthogonal_3_1_row1 b c d
  · subst a
    exact orthogonal_3_1_row2 b c d
  · subst a
    exact orthogonal_3_1_row3 b c d
  · subst a
    exact orthogonal_3_1_row4 b c d
  · subst a
    exact orthogonal_3_1_row5 b c d
  · subst a
    exact orthogonal_3_1_row6 b c d
  · subst a
    exact orthogonal_3_1_row7 b c d

theorem orthogonal_3_2_row0 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_3_2_row1 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_3_2_row2 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_3_2_row3 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_3_2_row4 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_3_2_row5 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_3_2_row6 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_3_2_row7 : ∀ b c d : ColorIndex,
    (compose Q3 Q2) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_3_2 : (compose Q3 Q2) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_3_2_row0 b c d
  · subst a
    exact orthogonal_3_2_row1 b c d
  · subst a
    exact orthogonal_3_2_row2 b c d
  · subst a
    exact orthogonal_3_2_row3 b c d
  · subst a
    exact orthogonal_3_2_row4 b c d
  · subst a
    exact orthogonal_3_2_row5 b c d
  · subst a
    exact orthogonal_3_2_row6 b c d
  · subst a
    exact orthogonal_3_2_row7 b c d

theorem orthogonal_3_3_row0 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 0 b c d = (tensorScale 120 Q3) 0 b c d := by decide +kernel

theorem orthogonal_3_3_row1 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 1 b c d = (tensorScale 120 Q3) 1 b c d := by decide +kernel

theorem orthogonal_3_3_row2 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 2 b c d = (tensorScale 120 Q3) 2 b c d := by decide +kernel

theorem orthogonal_3_3_row3 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 3 b c d = (tensorScale 120 Q3) 3 b c d := by decide +kernel

theorem orthogonal_3_3_row4 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 4 b c d = (tensorScale 120 Q3) 4 b c d := by decide +kernel

theorem orthogonal_3_3_row5 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 5 b c d = (tensorScale 120 Q3) 5 b c d := by decide +kernel

theorem orthogonal_3_3_row6 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 6 b c d = (tensorScale 120 Q3) 6 b c d := by decide +kernel

theorem orthogonal_3_3_row7 : ∀ b c d : ColorIndex,
    (compose Q3 Q3) 7 b c d = (tensorScale 120 Q3) 7 b c d := by decide +kernel

theorem orthogonal_3_3 : (compose Q3 Q3) = (tensorScale 120 Q3) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_3_3_row0 b c d
  · subst a
    exact orthogonal_3_3_row1 b c d
  · subst a
    exact orthogonal_3_3_row2 b c d
  · subst a
    exact orthogonal_3_3_row3 b c d
  · subst a
    exact orthogonal_3_3_row4 b c d
  · subst a
    exact orthogonal_3_3_row5 b c d
  · subst a
    exact orthogonal_3_3_row6 b c d
  · subst a
    exact orthogonal_3_3_row7 b c d

theorem orthogonal_3_4_row0 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_3_4_row1 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_3_4_row2 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_3_4_row3 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_3_4_row4 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_3_4_row5 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_3_4_row6 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_3_4_row7 : ∀ b c d : ColorIndex,
    (compose Q3 Q4) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_3_4 : (compose Q3 Q4) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_3_4_row0 b c d
  · subst a
    exact orthogonal_3_4_row1 b c d
  · subst a
    exact orthogonal_3_4_row2 b c d
  · subst a
    exact orthogonal_3_4_row3 b c d
  · subst a
    exact orthogonal_3_4_row4 b c d
  · subst a
    exact orthogonal_3_4_row5 b c d
  · subst a
    exact orthogonal_3_4_row6 b c d
  · subst a
    exact orthogonal_3_4_row7 b c d

theorem orthogonal_4_0_row0 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_4_0_row1 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_4_0_row2 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_4_0_row3 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_4_0_row4 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_4_0_row5 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_4_0_row6 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_4_0_row7 : ∀ b c d : ColorIndex,
    (compose Q4 Q0) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_4_0 : (compose Q4 Q0) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_4_0_row0 b c d
  · subst a
    exact orthogonal_4_0_row1 b c d
  · subst a
    exact orthogonal_4_0_row2 b c d
  · subst a
    exact orthogonal_4_0_row3 b c d
  · subst a
    exact orthogonal_4_0_row4 b c d
  · subst a
    exact orthogonal_4_0_row5 b c d
  · subst a
    exact orthogonal_4_0_row6 b c d
  · subst a
    exact orthogonal_4_0_row7 b c d

theorem orthogonal_4_1_row0 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_4_1_row1 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_4_1_row2 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_4_1_row3 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_4_1_row4 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_4_1_row5 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_4_1_row6 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_4_1_row7 : ∀ b c d : ColorIndex,
    (compose Q4 Q1) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_4_1 : (compose Q4 Q1) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_4_1_row0 b c d
  · subst a
    exact orthogonal_4_1_row1 b c d
  · subst a
    exact orthogonal_4_1_row2 b c d
  · subst a
    exact orthogonal_4_1_row3 b c d
  · subst a
    exact orthogonal_4_1_row4 b c d
  · subst a
    exact orthogonal_4_1_row5 b c d
  · subst a
    exact orthogonal_4_1_row6 b c d
  · subst a
    exact orthogonal_4_1_row7 b c d

theorem orthogonal_4_2_row0 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_4_2_row1 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_4_2_row2 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_4_2_row3 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_4_2_row4 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_4_2_row5 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_4_2_row6 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_4_2_row7 : ∀ b c d : ColorIndex,
    (compose Q4 Q2) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_4_2 : (compose Q4 Q2) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_4_2_row0 b c d
  · subst a
    exact orthogonal_4_2_row1 b c d
  · subst a
    exact orthogonal_4_2_row2 b c d
  · subst a
    exact orthogonal_4_2_row3 b c d
  · subst a
    exact orthogonal_4_2_row4 b c d
  · subst a
    exact orthogonal_4_2_row5 b c d
  · subst a
    exact orthogonal_4_2_row6 b c d
  · subst a
    exact orthogonal_4_2_row7 b c d

theorem orthogonal_4_3_row0 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 0 b c d = (zeroTensor) 0 b c d := by decide +kernel

theorem orthogonal_4_3_row1 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 1 b c d = (zeroTensor) 1 b c d := by decide +kernel

theorem orthogonal_4_3_row2 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 2 b c d = (zeroTensor) 2 b c d := by decide +kernel

theorem orthogonal_4_3_row3 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 3 b c d = (zeroTensor) 3 b c d := by decide +kernel

theorem orthogonal_4_3_row4 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 4 b c d = (zeroTensor) 4 b c d := by decide +kernel

theorem orthogonal_4_3_row5 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 5 b c d = (zeroTensor) 5 b c d := by decide +kernel

theorem orthogonal_4_3_row6 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 6 b c d = (zeroTensor) 6 b c d := by decide +kernel

theorem orthogonal_4_3_row7 : ∀ b c d : ColorIndex,
    (compose Q4 Q3) 7 b c d = (zeroTensor) 7 b c d := by decide +kernel

theorem orthogonal_4_3 : (compose Q4 Q3) = (zeroTensor) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_4_3_row0 b c d
  · subst a
    exact orthogonal_4_3_row1 b c d
  · subst a
    exact orthogonal_4_3_row2 b c d
  · subst a
    exact orthogonal_4_3_row3 b c d
  · subst a
    exact orthogonal_4_3_row4 b c d
  · subst a
    exact orthogonal_4_3_row5 b c d
  · subst a
    exact orthogonal_4_3_row6 b c d
  · subst a
    exact orthogonal_4_3_row7 b c d

theorem orthogonal_4_4_row0 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 0 b c d = (tensorScale 120 Q4) 0 b c d := by decide +kernel

theorem orthogonal_4_4_row1 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 1 b c d = (tensorScale 120 Q4) 1 b c d := by decide +kernel

theorem orthogonal_4_4_row2 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 2 b c d = (tensorScale 120 Q4) 2 b c d := by decide +kernel

theorem orthogonal_4_4_row3 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 3 b c d = (tensorScale 120 Q4) 3 b c d := by decide +kernel

theorem orthogonal_4_4_row4 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 4 b c d = (tensorScale 120 Q4) 4 b c d := by decide +kernel

theorem orthogonal_4_4_row5 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 5 b c d = (tensorScale 120 Q4) 5 b c d := by decide +kernel

theorem orthogonal_4_4_row6 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 6 b c d = (tensorScale 120 Q4) 6 b c d := by decide +kernel

theorem orthogonal_4_4_row7 : ∀ b c d : ColorIndex,
    (compose Q4 Q4) 7 b c d = (tensorScale 120 Q4) 7 b c d := by decide +kernel

theorem orthogonal_4_4 : (compose Q4 Q4) = (tensorScale 120 Q4) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact orthogonal_4_4_row0 b c d
  · subst a
    exact orthogonal_4_4_row1 b c d
  · subst a
    exact orthogonal_4_4_row2 b c d
  · subst a
    exact orthogonal_4_4_row3 b c d
  · subst a
    exact orthogonal_4_4_row4 b c d
  · subst a
    exact orthogonal_4_4_row5 b c d
  · subst a
    exact orthogonal_4_4_row6 b c d
  · subst a
    exact orthogonal_4_4_row7 b c d

theorem eigenaction_0_row0 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 0 b c d = (tensorScale 432 Q0) 0 b c d := by decide +kernel

theorem eigenaction_0_row1 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 1 b c d = (tensorScale 432 Q0) 1 b c d := by decide +kernel

theorem eigenaction_0_row2 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 2 b c d = (tensorScale 432 Q0) 2 b c d := by decide +kernel

theorem eigenaction_0_row3 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 3 b c d = (tensorScale 432 Q0) 3 b c d := by decide +kernel

theorem eigenaction_0_row4 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 4 b c d = (tensorScale 432 Q0) 4 b c d := by decide +kernel

theorem eigenaction_0_row5 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 5 b c d = (tensorScale 432 Q0) 5 b c d := by decide +kernel

theorem eigenaction_0_row6 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 6 b c d = (tensorScale 432 Q0) 6 b c d := by decide +kernel

theorem eigenaction_0_row7 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q0) 7 b c d = (tensorScale 432 Q0) 7 b c d := by decide +kernel

theorem eigenaction_0 : (compose (fun a b c d => X3Table a c b d) Q0) = (tensorScale 432 Q0) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact eigenaction_0_row0 b c d
  · subst a
    exact eigenaction_0_row1 b c d
  · subst a
    exact eigenaction_0_row2 b c d
  · subst a
    exact eigenaction_0_row3 b c d
  · subst a
    exact eigenaction_0_row4 b c d
  · subst a
    exact eigenaction_0_row5 b c d
  · subst a
    exact eigenaction_0_row6 b c d
  · subst a
    exact eigenaction_0_row7 b c d

theorem eigenaction_1_row0 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 0 b c d = (tensorScale 144 Q1) 0 b c d := by decide +kernel

theorem eigenaction_1_row1 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 1 b c d = (tensorScale 144 Q1) 1 b c d := by decide +kernel

theorem eigenaction_1_row2 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 2 b c d = (tensorScale 144 Q1) 2 b c d := by decide +kernel

theorem eigenaction_1_row3 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 3 b c d = (tensorScale 144 Q1) 3 b c d := by decide +kernel

theorem eigenaction_1_row4 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 4 b c d = (tensorScale 144 Q1) 4 b c d := by decide +kernel

theorem eigenaction_1_row5 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 5 b c d = (tensorScale 144 Q1) 5 b c d := by decide +kernel

theorem eigenaction_1_row6 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 6 b c d = (tensorScale 144 Q1) 6 b c d := by decide +kernel

theorem eigenaction_1_row7 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q1) 7 b c d = (tensorScale 144 Q1) 7 b c d := by decide +kernel

theorem eigenaction_1 : (compose (fun a b c d => X3Table a c b d) Q1) = (tensorScale 144 Q1) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact eigenaction_1_row0 b c d
  · subst a
    exact eigenaction_1_row1 b c d
  · subst a
    exact eigenaction_1_row2 b c d
  · subst a
    exact eigenaction_1_row3 b c d
  · subst a
    exact eigenaction_1_row4 b c d
  · subst a
    exact eigenaction_1_row5 b c d
  · subst a
    exact eigenaction_1_row6 b c d
  · subst a
    exact eigenaction_1_row7 b c d

theorem eigenaction_2_row0 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 0 b c d = (tensorScale 176 Q2) 0 b c d := by decide +kernel

theorem eigenaction_2_row1 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 1 b c d = (tensorScale 176 Q2) 1 b c d := by decide +kernel

theorem eigenaction_2_row2 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 2 b c d = (tensorScale 176 Q2) 2 b c d := by decide +kernel

theorem eigenaction_2_row3 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 3 b c d = (tensorScale 176 Q2) 3 b c d := by decide +kernel

theorem eigenaction_2_row4 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 4 b c d = (tensorScale 176 Q2) 4 b c d := by decide +kernel

theorem eigenaction_2_row5 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 5 b c d = (tensorScale 176 Q2) 5 b c d := by decide +kernel

theorem eigenaction_2_row6 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 6 b c d = (tensorScale 176 Q2) 6 b c d := by decide +kernel

theorem eigenaction_2_row7 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q2) 7 b c d = (tensorScale 176 Q2) 7 b c d := by decide +kernel

theorem eigenaction_2 : (compose (fun a b c d => X3Table a c b d) Q2) = (tensorScale 176 Q2) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact eigenaction_2_row0 b c d
  · subst a
    exact eigenaction_2_row1 b c d
  · subst a
    exact eigenaction_2_row2 b c d
  · subst a
    exact eigenaction_2_row3 b c d
  · subst a
    exact eigenaction_2_row4 b c d
  · subst a
    exact eigenaction_2_row5 b c d
  · subst a
    exact eigenaction_2_row6 b c d
  · subst a
    exact eigenaction_2_row7 b c d

theorem eigenaction_3_row0 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 0 b c d = (tensorScale 216 Q3) 0 b c d := by decide +kernel

theorem eigenaction_3_row1 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 1 b c d = (tensorScale 216 Q3) 1 b c d := by decide +kernel

theorem eigenaction_3_row2 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 2 b c d = (tensorScale 216 Q3) 2 b c d := by decide +kernel

theorem eigenaction_3_row3 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 3 b c d = (tensorScale 216 Q3) 3 b c d := by decide +kernel

theorem eigenaction_3_row4 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 4 b c d = (tensorScale 216 Q3) 4 b c d := by decide +kernel

theorem eigenaction_3_row5 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 5 b c d = (tensorScale 216 Q3) 5 b c d := by decide +kernel

theorem eigenaction_3_row6 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 6 b c d = (tensorScale 216 Q3) 6 b c d := by decide +kernel

theorem eigenaction_3_row7 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q3) 7 b c d = (tensorScale 216 Q3) 7 b c d := by decide +kernel

theorem eigenaction_3 : (compose (fun a b c d => X3Table a c b d) Q3) = (tensorScale 216 Q3) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact eigenaction_3_row0 b c d
  · subst a
    exact eigenaction_3_row1 b c d
  · subst a
    exact eigenaction_3_row2 b c d
  · subst a
    exact eigenaction_3_row3 b c d
  · subst a
    exact eigenaction_3_row4 b c d
  · subst a
    exact eigenaction_3_row5 b c d
  · subst a
    exact eigenaction_3_row6 b c d
  · subst a
    exact eigenaction_3_row7 b c d

theorem eigenaction_4_row0 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 0 b c d = (tensorScale 504 Q4) 0 b c d := by decide +kernel

theorem eigenaction_4_row1 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 1 b c d = (tensorScale 504 Q4) 1 b c d := by decide +kernel

theorem eigenaction_4_row2 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 2 b c d = (tensorScale 504 Q4) 2 b c d := by decide +kernel

theorem eigenaction_4_row3 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 3 b c d = (tensorScale 504 Q4) 3 b c d := by decide +kernel

theorem eigenaction_4_row4 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 4 b c d = (tensorScale 504 Q4) 4 b c d := by decide +kernel

theorem eigenaction_4_row5 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 5 b c d = (tensorScale 504 Q4) 5 b c d := by decide +kernel

theorem eigenaction_4_row6 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 6 b c d = (tensorScale 504 Q4) 6 b c d := by decide +kernel

theorem eigenaction_4_row7 : ∀ b c d : ColorIndex,
    (compose (fun a b c d => X3Table a c b d) Q4) 7 b c d = (tensorScale 504 Q4) 7 b c d := by decide +kernel

theorem eigenaction_4 : (compose (fun a b c d => X3Table a c b d) Q4) = (tensorScale 504 Q4) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact eigenaction_4_row0 b c d
  · subst a
    exact eigenaction_4_row1 b c d
  · subst a
    exact eigenaction_4_row2 b c d
  · subst a
    exact eigenaction_4_row3 b c d
  · subst a
    exact eigenaction_4_row4 b c d
  · subst a
    exact eigenaction_4_row5 b c d
  · subst a
    exact eigenaction_4_row6 b c d
  · subst a
    exact eigenaction_4_row7 b c d

theorem scaled_projectors_sum_row0 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 0 b c d = (tensorScale 120 identity) 0 b c d := by decide +kernel

theorem scaled_projectors_sum_row1 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 1 b c d = (tensorScale 120 identity) 1 b c d := by decide +kernel

theorem scaled_projectors_sum_row2 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 2 b c d = (tensorScale 120 identity) 2 b c d := by decide +kernel

theorem scaled_projectors_sum_row3 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 3 b c d = (tensorScale 120 identity) 3 b c d := by decide +kernel

theorem scaled_projectors_sum_row4 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 4 b c d = (tensorScale 120 identity) 4 b c d := by decide +kernel

theorem scaled_projectors_sum_row5 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 5 b c d = (tensorScale 120 identity) 5 b c d := by decide +kernel

theorem scaled_projectors_sum_row6 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 6 b c d = (tensorScale 120 identity) 6 b c d := by decide +kernel

theorem scaled_projectors_sum_row7 : ∀ b c d : ColorIndex,
    (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) 7 b c d = (tensorScale 120 identity) 7 b c d := by decide +kernel

theorem scaled_projectors_sum : (tensorAdd Q0 (tensorAdd Q1 (tensorAdd Q2 (tensorAdd Q3 Q4)))) = (tensorScale 120 identity) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact scaled_projectors_sum_row0 b c d
  · subst a
    exact scaled_projectors_sum_row1 b c d
  · subst a
    exact scaled_projectors_sum_row2 b c d
  · subst a
    exact scaled_projectors_sum_row3 b c d
  · subst a
    exact scaled_projectors_sum_row4 b c d
  · subst a
    exact scaled_projectors_sum_row5 b c d
  · subst a
    exact scaled_projectors_sum_row6 b c d
  · subst a
    exact scaled_projectors_sum_row7 b c d

theorem spectral_decomposition_table_row0 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 0 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 0 b c d := by decide +kernel

theorem spectral_decomposition_table_row1 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 1 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 1 b c d := by decide +kernel

theorem spectral_decomposition_table_row2 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 2 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 2 b c d := by decide +kernel

theorem spectral_decomposition_table_row3 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 3 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 3 b c d := by decide +kernel

theorem spectral_decomposition_table_row4 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 4 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 4 b c d := by decide +kernel

theorem spectral_decomposition_table_row5 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 5 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 5 b c d := by decide +kernel

theorem spectral_decomposition_table_row6 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 6 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 6 b c d := by decide +kernel

theorem spectral_decomposition_table_row7 : ∀ b c d : ColorIndex,
    (tensorScale 120 (fun a b c d => X3Table a c b d)) 7 b c d = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) 7 b c d := by decide +kernel

theorem spectral_decomposition_table : (tensorScale 120 (fun a b c d => X3Table a c b d)) = (tensorAdd (tensorScale 432 Q0) (tensorAdd (tensorScale 144 Q1) (tensorAdd (tensorScale 176 Q2) (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4))))) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact spectral_decomposition_table_row0 b c d
  · subst a
    exact spectral_decomposition_table_row1 b c d
  · subst a
    exact spectral_decomposition_table_row2 b c d
  · subst a
    exact spectral_decomposition_table_row3 b c d
  · subst a
    exact spectral_decomposition_table_row4 b c d
  · subst a
    exact spectral_decomposition_table_row5 b c d
  · subst a
    exact spectral_decomposition_table_row6 b c d
  · subst a
    exact spectral_decomposition_table_row7 b c d

theorem scaled_projector_orthogonality (i j : Fin 5) :
    compose (scaledProjector i) (scaledProjector j) =
      if i = j then tensorScale 120 (scaledProjector i) else zeroTensor := by
  have hi := (by decide +kernel : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i
  have hj := (by decide +kernel : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) j
  rcases hi with hi | hi | hi | hi | hi <;> subst i
  all_goals rcases hj with hj | hj | hj | hj | hj <;> subst j
  · exact orthogonal_0_0
  · exact orthogonal_0_1
  · exact orthogonal_0_2
  · exact orthogonal_0_3
  · exact orthogonal_0_4
  · exact orthogonal_1_0
  · exact orthogonal_1_1
  · exact orthogonal_1_2
  · exact orthogonal_1_3
  · exact orthogonal_1_4
  · exact orthogonal_2_0
  · exact orthogonal_2_1
  · exact orthogonal_2_2
  · exact orthogonal_2_3
  · exact orthogonal_2_4
  · exact orthogonal_3_0
  · exact orthogonal_3_1
  · exact orthogonal_3_2
  · exact orthogonal_3_3
  · exact orthogonal_3_4
  · exact orthogonal_4_0
  · exact orthogonal_4_1
  · exact orthogonal_4_2
  · exact orthogonal_4_3
  · exact orthogonal_4_4

theorem scaled_projector_trace : ∀ i : Fin 5,
    tensorTrace (scaledProjector i) = (120 * projectorRank i, 0) := by decide +kernel

theorem gadget_eigenaction (i : Fin 5) :
    compose Y (scaledProjector i) = tensorScale (eigenvalue i) (scaledProjector i) := by
  rw [Y_checked]
  have hi := (by decide +kernel : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i
  rcases hi with hi | hi | hi | hi | hi <;> subst i
  · exact eigenaction_0
  · exact eigenaction_1
  · exact eigenaction_2
  · exact eigenaction_3
  · exact eigenaction_4

theorem gadget_spectral_decomposition :
    tensorScale 120 Y =
    tensorAdd (tensorScale 432 Q0)
      (tensorAdd (tensorScale 144 Q1)
      (tensorAdd (tensorScale 176 Q2)
      (tensorAdd (tensorScale 216 Q3) (tensorScale 504 Q4)))) := by
  rw [Y_checked]
  exact spectral_decomposition_table

#print axioms scaled_projector_orthogonality
#print axioms scaled_projector_trace
#print axioms scaled_projectors_sum
#print axioms gadget_eigenaction
#print axioms gadget_spectral_decomposition

end Color
