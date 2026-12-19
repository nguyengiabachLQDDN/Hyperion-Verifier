"""Bộ kiểm chứng Semantic Git Diff và cài đặt Git Pre-Commit Hook cho HYPERION."""

from hyperion.gitdiff.verifier import install_pre_commit_hook, verify_git_diff

__all__ = ["verify_git_diff", "install_pre_commit_hook"]
