#!/bin/sh
# Maintain the patches of this directory (plain `git diff` files with an
# indented rationale header, applied by hax at extraction; see README.md).
#
#   regen.sh stack <dir>         check out HEAD in a new detached worktree <dir> and
#                                apply the patches there, one commit each
#                                ("extraction patch NNNN-name"). Edit, `git rebase -i`,
#                                `git cherry-pick` there as usual.
#   regen.sh export <dir> [base] write one patch per commit of <base>..HEAD of the
#                                worktree <dir> (default base: HEAD of this checkout),
#                                replacing the patch files of this directory.
#
# Why not `git format-patch`: hax applies the files with `git apply`, which
# also parses `--- a/..`/`+++ b/..` lines inside a commit message (a quoted
# diff) as a diff and then fails. The header is therefore indented by 4 spaces.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
rel=openmls/hax-patches
ident='-c user.name=hax-patches -c user.email=hax-patches@localhost'
case "$1" in
stack)
  dir=${2:?worktree directory}
  git -C "$root" worktree add --detach "$dir" HEAD
  for p in "$root/$rel"/[0-9][0-9][0-9][0-9]-*.patch; do
    n=$(basename "$p" .patch)
    git -C "$dir" apply --index "$p"
    { echo "extraction patch $n"; echo; awk '/^diff --git/{exit} {sub(/^    /,""); print}' "$p"; } |
      git -C "$dir" $ident commit -q -F -
  done
  echo "patches applied as commits in $dir"
  ;;
export)
  dir=${2:?worktree directory}; base=${3:-$(git -C "$root" rev-parse HEAD)}
  gd=$(git -C "$dir" rev-parse --git-dir)
  if [ -e "$gd/rebase-merge" ] || [ -e "$gd/rebase-apply" ] || [ -n "$(git -C "$dir" status --porcelain --untracked-files=no)" ]; then
    echo "$dir: rebase in progress or dirty worktree, finish it first" >&2; exit 1
  fi
  rm -f "$root/$rel"/[0-9][0-9][0-9][0-9]-*.patch
  i=0
  for c in $(git -C "$dir" rev-list --reverse "$base..HEAD"); do
    n=$(git -C "$dir" log -1 --format=%s "$c" | sed 's/^extraction patch //')
    { git -C "$dir" log -1 --format=%b "$c" | sed 's/^/    /; s/ *$//'
      echo; git -C "$dir" diff --no-color "$c^" "$c"; } > "$root/$rel/$n.patch"
    i=$((i+1))
  done
  echo "$i patches written"
  ;;
*) sed -n '2,15p' "$0"; exit 1 ;;
esac
